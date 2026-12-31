import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Modules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.GroundSectionAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Transport.Frame (rowModuleFunctor)
open Language.Thick (coh)
open scoped NNReal ENNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

section
variable {G B S ι : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  {A : Rich 𝔸}

variable (𝔸) in
structure Exhibit (κ : Kind 𝒜) (h : G) (η : ℝ) where
  {R : Type} [ring : Ring R] [algebra : Algebra ℚ R] [big : BigLength R]
  V : GrMod 𝒜 (ModuleCat.{0} R)
  M : GrMod 𝒜 (Spaces R)
  Q : 𝔸.Mod R
  casts : Casts V ((rowModuleFunctor _ 𝒜).obj M) κ h (reach r) η
  near : IsNear κ h (reach r) M Q η

attribute [instance] Exhibit.ring Exhibit.algebra Exhibit.big

theorem Scale.agree_exhibits [HasStandard 𝔸] (D : Scale ι A) {ω η ε} (m : IsModulus D.𝒰 ω) (pos : 0 < ε) (η0 : 0 ≤ η) : ∀ᶠ i in D.𝒰, ∀ x y : Exhibit 𝔸 (D.κ i) (D.h i) η,
    (∀ {α β : Type} [Fintype α] [Fintype β] (a : α → window (D.κ i) (D.h i) (reach r)) (b : β → window (D.κ i) (D.h i) (reach r)) (s : α → β → B), (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
      ∃ t ≠ ∞, 𝔤 (matrix x.V (a · |>.1) (b · |>.1) s).range ⊥ = t ∧ 𝔤 (matrix y.V (a · |>.1) (b · |>.1) s).range ⊥ = t) → IsOnto y.V (D.κ i) (D.h i) (reach r) →
    (D.κ i).Under (D.h i) (ω i) x.Q → (D.κ i).Under (D.h i) (ω i) y.Q → Tendsto (ω i) (𝓝[>] 0) (𝓝 0) → |D.t x.Q - D.t y.Q| ≤ Scale.slack r * η + ε := by
  filter_upwards [D.agree m pos η0] with i agree x y same onto u v lim
  obtain ⟨z, rfl, rfl⟩ : ∃ z : Bool → Exhibit 𝔸 (D.κ i) (D.h i) η, z true = x ∧ z false = y := ⟨(cond · x y), rfl, rfl⟩
  have l := @agree Unit (pure ()) (fun k _ => (z k).R) (fun k _ => (z k).ring) (fun k _ => (z k).algebra) (fun k _ => (z k).big) (fun _ _ => 1) (fun k _ => (z k).M)
    (fun k _ => (z k).Q) (fun _ _ => η) (fun k _ => (z k).V)
    ⟨fun k a m => ⟨_, .of_forall fun _ => (ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top ((z k).casts.finite m))).ge⟩,
      fun a b s m => (same a b s m).imp fun _ h => ⟨h.1, fun k => tendsto_const_nhds.congr fun _ => by cases k; exacts [((one_mul _).trans h.2.2).symm, ((one_mul _).trans h.2.1).symm]⟩⟩
    (fun k a => ⟨(1 : ℝ≥0) * len ((z k).M.obj a), .of_forall fun _ => le_rfl⟩) (fun _ => onto) (fun k _ => (z k).casts) (fun k _ => ⟨(z k).near, (one_mul η).le⟩)
    (fun k θ m _ => (one_mul _).trans_le (by cases k; exacts [v θ m, u θ m])) lim
  simpa only [NNReal.coe_one, one_mul] using! eventually_pure.1 l

end

variable {P R : Type} [Ring R] [BigLength R] [Grand.Limit.Divisors P] {d K N : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {z W h a b : Deg H} {η : ℝ}

variable (Y H) in
abbrev intoGround : Robustness.Link.Wide.Into Y.all H X.self := ⟨Diagonal.PartialClassEmbedding.ground Y, Diagonal.PartialClassEmbedding.ground_mem Y, Diagonal.PartialClassEmbedding.isProper_ground Y H⟩

abbrev lowered {C : Type*} [Category C] [Preadditive C] (M : GrMod (Y.all.deg H) C) : GrMod (X.self.all.deg H) C := (intoGround Y H).map.res M

omit [NeZero d] in
theorem act_lowered {C : Type*} [Category C] [Preadditive C] (M : GrMod (Y.all.deg H) C) {x} (m : x ∈ X.self.all.deg H (b - a)) :
    (lowered M).act a b x = M.act a b ((intoGround Y H).map.alg x) := M.restrict_act _ _ (intoGround Y H).map.alg_mem m

omit [NeZero d] in
theorem kind_eq : kind Y z W = Robustness.Link.Wide.kindOf Y.all {W} {z} := by simp only [Robustness.Link.Wide.kindOf, Set.image_singleton]; rfl

omit [NeZero d] in
theorem IsNear.lowered [Algebra ℚ R] {M} {Q : (Y.all.axes H).Mod R} (k : IsNear (kind Y z W) h K M Q η) : IsNear (kind X.self z W) h K (lowered M) ((intoGround Y H).cx Q) η := by
  let F := GrMod.restrictF (Spaces R) (intoGround Y H).map.deg (intoGround Y H).map.alg (intoGround Y H).map.alg_mem
  have inv {M : GrMod (Y.all.deg H) (Spaces R)} {c} (k : (kind Y z W).Inverts M c) : (kind X.self z W).Inverts (F.obj M) c := by
    rintro _ rfl
    exact (congrArg IsIso ((act_lowered (a := c - z) (b := c) M (by rw [sub_sub_cancel]; exact ((X.self.all.cox H).form z).mem)).trans
      (congrArg _ ((intoGround Y H).map_form z)))).mpr (k _ rfl)
  obtain ⟨has, ⟨Z, u, v, l⟩, reg⟩ := k
  rw [kind_eq] at has
  exact ⟨by rw [kind_eq]; exact (intoGround Y H).has_wideDirectImage has, NearCommonModule.iso (V := F.obj (coh 0 Q)) (Far.Line.coh_direct (intoGround Y H).proper.axes 0 Q).some.symm
    ⟨F.obj Z, F.map u, F.map v, fun n o => ⟨⟨inv (l n o).1.1, inv (l n o).1.2.1, inv (l n o).1.2.2⟩, (l n o).2⟩⟩,
    fun n o => (congrArg₂ (· - ·) (Far.Line.row_direct ..) (Far.Line.len_direct ..)).trans_le (reg n o)⟩

omit [NeZero d] in
theorem Casts.lowered {V} {M : GrMod (Y.all.deg H) (Spaces R)} (k : Casts V ((rowModuleFunctor _ _).obj M) (kind Y z W) h K η) :
    Casts (lowered V) ((rowModuleFunctor _ _).obj (lowered M)) (kind X.self z W) h K η := by
  have sub : window (kind X.self z W) h K ⊆ window (kind Y z W) h K := fun _ => .imp fun _ => .imp_right (.imp_right (by rintro ⟨_, rfl, e⟩; exact ⟨_, rfl, e⟩))
  obtain ⟨fin, f, l⟩ := k
  refine ⟨(fin <| sub ·), ⟨fun a => f.app ⟨a, sub a.2⟩, fun a b s m => ?_⟩, l⟩
  have key (F : Spaces R ⥤ ModuleCat.{0} R) [F.Additive] : ((GrMod.mapCoefficientsFunctor _ F).obj M).act a b ((intoGround Y H).map.alg s) = ((GrMod.mapCoefficientsFunctor _ F).obj (Generic.lowered M)).act a b s :=
    congrArg F.map (act_lowered M m).symm
  rw [act_lowered V m]
  exact (f.comm ⟨a, sub a.2⟩ ⟨b, sub b.2⟩ ((intoGround Y H).map.alg_mem _ _ m)).trans (congrArg (_ ≫ ·) (key _))

structure Scale.Lies (D₀ : Scale ℕ (X.self.all.rich H)) (D : Scale ℕ (Y.all.rich H)) : Prop where
  filter : D.𝒰 = D₀.𝒰
  degree (i : ℕ) : D.h i = D₀.h i
  kind (i : ℕ) : ∃ z W, D₀.κ i = kind X.self z W ∧ D.κ i = kind Y z W
  test {i : ℕ} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} : (D.κ i).Has (D.h i) E → D₀.t ((intoGround Y H).cx E) = D.t E

set_option maxHeartbeats 1600000 in
theorem Scale.Lies.across [HasStandard (X.self.all.axes H)] {D₀ : Scale ℕ (X.self.all.rich H)} {D : Scale ℕ (Y.all.rich H)} (link : D₀.Lies D) {R R₀ : ℕ → Type} [∀ i, Ring (R i)]
    [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] [∀ i, Ring (R₀ i)] [∀ i, Algebra ℚ (R₀ i)] [∀ i, BigLength (R₀ i)] {M : Weak N D.𝒰 fun i => D.stage (R i) i}
    {M₀ : Weak N D₀.𝒰 fun i => D₀.stage (R₀ i) i} (ρ : M.FiniteModuleReading (reach d)) (ρ₀ : M₀.FiniteModuleReading (reach d)) {U V U₀ V₀} (reg : M.Steady U ∧ M.Steady V ∧ 0 < η ∧ M.KoszulHomologyLE V U η)
    (reg₀ : M₀.Steady U₀ ∧ M₀.Steady V₀ ∧ 0 < η ∧ M₀.KoszulHomologyLE V₀ U₀ η)
    (same : ∀ i {α β : Type} [Fintype α] [Fintype β] (a : α → window (D₀.κ i) (D₀.h i) (reach d)) (b : β → window (D₀.κ i) (D₀.h i) (reach d)) (s : α → β → _),
      (∀ i j, s i j ∈ X.self.all.deg H (b j - a i)) → ∃ t ≠ ∞, 𝔤 (matrix (lowered ((V i).mod (U i))) (a · |>.1) (b · |>.1) s).range ⊥ = t ∧
        𝔤 (matrix ((V₀ i).mod (U₀ i)) (a · |>.1) (b · |>.1) s).range ⊥ = t) (s : ℤˣ) :
    D₀.bracket (R := R₀) s (ρ₀.mod V₀ U₀) ≤ D.bracket (R := R) s (ρ.mod V U) + (Scale.slack d + 6 * reach d ^ 2) * N * η := le_of_forall_pos_le_add fun ε p => by
  replace p := div_pos p three_pos
  obtain ⟨⟨Q, deep, near⟩, Q₀, deep₀, near₀⟩ := And.intro (ρ.rounds reg.1 reg.2.1 reg.2.2.1 reg.2.2.2) (ρ₀.rounds reg₀.1 reg₀.2.1 reg₀.2.2.1 reg₀.2.2.2)
  have modulus : IsModulus D₀.𝒰 fun i θ => (D.κ i).gauge (D.h i) θ (Q i) := (congrArg (fun U : Ultrafilter ℕ => IsModulus U _) link.filter).mp deep.modulus
  have first := (near.and (abs_rank_sub (D.extends_bracket R s) deep (near.mono fun _ => And.right) p)).filter_mono (congrArg Ultrafilter.toFilter link.filter).ge
  obtain ⟨i, ⟨near, close⟩, near₀, close₀, agree⟩ := (first.and <| near₀.and <| (abs_rank_sub (D₀.extends_bracket R₀ s) deep₀ (near₀.mono fun _ => And.right) p).and <|
    D₀.agree_exhibits (η := N * η) (modulus.add deep₀.modulus) p (mul_nonneg N.cast_nonneg reg.2.2.1.le)).exists
  have lower {V : GrMod (Y.all.deg H) (ModuleCat.{0} (R i))} {M} {Q : (Y.all.axes H).Mod (R i)} (k : Casts V ((rowModuleFunctor _ _).obj M) (D.κ i) (D.h i) (reach d) (N * η) ∧
      IsNear (D.κ i) (D.h i) (reach d) M Q (N * η)) : (Casts (lowered V) ((rowModuleFunctor _ _).obj (lowered M)) (D₀.κ i) (D₀.h i) (reach d) (N * η) ∧
      IsNear (D₀.κ i) (D₀.h i) (reach d) (lowered M) ((intoGround Y H).cx Q) (N * η)) ∧ ∀ θ, (D₀.κ i).gauge (D₀.h i) θ ((intoGround Y H).cx Q) ≤ (D.κ i).gauge (D.h i) θ Q := by
    obtain ⟨z, W, x, y⟩ := link.kind i
    rw [x, ← link.degree]; rw [y] at k ⊢
    exact ⟨⟨k.1.lowered, k.2.lowered⟩, fun θ => by rw [kind_eq, kind_eq]; exact (intoGround Y H).gauge_wideDirectImage_le Q θ⟩
  obtain ⟨low, gauge⟩ := lower near
  have zero := tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := .Ioi 0))
  have l := agree ⟨_, _, _, low.1, low.2⟩ ⟨_, _, _, near₀.1, near₀.2⟩ (same i) (reg₀.2.1.isOnto U₀ i) (fun θ m => le_add_of_le_of_nonneg (gauge θ) (Kind.gauge_nonneg m.1))
    (fun θ m => le_add_of_nonneg_left (Kind.gauge_nonneg m.1))
    (by simpa using! (near.2.has.thick.add (zero.mul_const (size (D.h i) (Q i)))).add (near₀.2.has.thick.add (zero.mul_const (size (D₀.h i) (Q₀ i)))))
  have key {x y t u v : ℝ} (e : v = t) (l : |v - u| ≤ Scale.slack d * (N * η) + ε / 3) (a : |x - (s : ℤ) * t| ≤ 3 * reach d ^ 2 * (N * η) + ε / 3)
      (b : |y - (s : ℤ) * u| ≤ 3 * reach d ^ 2 * (N * η) + ε / 3) : y ≤ x + (Scale.slack d + 6 * reach d ^ 2) * N * η + ε := by
    rw [abs_le] at l a b
    obtain rfl | rfl := Int.units_eq_one_or s <;> push_cast at a b <;> linarith only [e, l.1, l.2, a.1, b.2]
  exact key (link.test near.2.has) l close close₀

end FormsAsCovers.Summit.Generic
