import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.FiniteModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Quotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankStability

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport GenericFibreTheory.Rational Generic QuaternionForms Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Rate.Fast (HasRows len_toSpaces)
open Transport.Frame (rowModuleFunctor gauge_eq)
open Robustness.Values (Bed Hall)

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
open Products.Rough (HasLengths)
open Robustness.Values (IsUniform Ground stage)
open Robustness.Ranks (IsRank)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {N n : ℕ} {η δ m : ℝ}

section
variable {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {V Q M : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {Γ : Bed H 𝕋} {X Y : Generic.Part V} {S : Set (Deg H)} {W W' : Deg H}

variable (d) in
irreducible_def height : ℕ := (exists_holds d).choose

variable (d) in
theorem height_pos : 0 < height d := height_def d ▸ (exists_holds d).choose_spec.1

structure IsKnown (Γ : Bed H 𝕋) (Y X : Generic.Part V) (W : Deg H) (S : Set (Deg H)) (η : ℝ) : Prop where
  odd : ∃ ι, Γ.R.IsRowMatrixModel V ι ∧ ∀ a, Weak.ample H a → Weak.Invariant ((Y.row a).map (ι a))
  finite (a : Deg H) : IsConvex a.1 → elen (V.obj a) ≠ ⊤
  kills (a : Deg H) : IsConvex a.1 → IsConvex (a + W).1 → V.act a (a + W) (𝕐.all.of W 1) = 0
  clear : ∃ t, Weak.ample H t ∧ IsConvex (t + W).1 ∧ Clear (Y.mod X) t (height d • t) η ∧ ∀ b ∈ S, (Weak.ample H b ∧ IsConvex (b + W).1) ∧ IsConvex (t - b).1 ∧ Clear (Y.mod X) b t η

def stops (l : List (Deg H × Deg H)) (N : ℕ) : Set (Deg H) := {a | ∃ q ∈ l, ∃ n ∈ Set.Icc 1 N, n • q.1 + q.2 = a}

def Runs (Q : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (N : ℕ) (η m : ℝ) (q : Deg H × Deg H) : Prop :=
  ∃ 𝔸 : Axes (𝕐.all.deg H) d, 𝔸.h = q.1 ∧ ∀ n ∈ Set.Icc 1 N, koszul 𝔸 Q (n • q.1 + q.2) ≤ .ofReal η ∧ elen (Q.obj (n • q.1 + q.2)) ≤ .ofReal m

structure Stands (Γ Δ : Bed H 𝕋) (Q M : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (W : Deg H) (S : Set (Deg H)) (η : ℝ) : Prop where
  less (a : Deg H) : Δ.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Δ.R a v ω
  onto : ∃ (Z ι : _) (p : Z ⟶ M), Δ.R.IsRowMatrixModel Z ι ∧ ∀ a, Function.Surjective (p.app a)
  kills (a b : Deg H) : M.act a b (𝕐.all.of W 1) = 0
  near : ∃ g : Shadow Q M S, ∀ a, Function.Surjective (g.app a) ∧ 𝔤 (g.app a).hom.ker ⊥ ≤ .ofReal ((d + 4) * η)

variable (Γ Y X W S) in
theorem exists_stands (pos : 0 ≤ η) : ∃ (Δ M : _), HasRows M ∧ (IsKnown Γ Y X W S η → Stands Γ Δ (Y.mod X) M W S η) := by
  classical
  by_cases k : IsKnown Γ Y X W S η; swap
  · exact ⟨Γ, Y.mod Y, fun _ => by rw [Generic.Part.elen_mod_obj, Gauge.eq_zero _ le_rfl]; simp, (k · |>.elim)⟩
  obtain ⟨⟨ι, of, odd⟩, fin, kills, t, am, cv, last, clear⟩ := k
  let T := {b | (Weak.ample H b ∧ IsConvex (b + W).1) ∧ IsConvex (t - b).1 ∧ Clear (Y.mod X) b t η}
  obtain ⟨Δ, ι, of, less⟩ := exists_spanning (S := T) Γ of fun a m => ⟨Γ.good m.1.1, odd a m.1.1⟩
  have first := (exists_holds d).choose_spec.2 (S := T) fin ⟨⟨am, cv⟩, Products.Rough.convex_of (Robustness.Values.convex_nsmul (Weak.isConvex_of_ample am) 0) (by module),
    fun _ => 1, fun _ => (sub_self t).symm ▸ SetLike.one_mem_graded _, by rw [iInf_const, GrMod.act_one]; exact (Rk.eq_zero LinearMap.ker_id.le).trans_le zero_le⟩ am (height_def d ▸ last) fun _ => And.right
  obtain ⟨M, fin, ⟨p, onto⟩, g, near⟩ := first
  refine ⟨Δ, M, fin, fun _ => ⟨less, ⟨_, ι, p, of, onto⟩, fun a b => kills_spanned (𝕐.all.cen W 1) (Tests.Filtration.of_mem W 1) (fun a m => ?_) p (onto a), g.mono clear,
    fun a => (near _).imp_right fun l => (gauge_eq ..).trans_le (l.trans ?_)⟩⟩
  · rw [Y.act_sub (by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem W 1)]
    exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($(kills a (Weak.isConvex_of_ample m.1.1) m.1.2) v.1))
  dsimp only; rw [ENNReal.ofReal_mul' pos, ← add_one_mul]; gcongr; norm_cast; omega

variable (d) in
def subquotientRuleConstant : ℝ := 2 * ((d + 2) * (2 ^ (d + 1) * (d + 4))) + 1

theorem zero_spaces (fin : HasRows M) {a b x} (z : M.act a b x = 0) : (spaces fin).act a b x = 0 := ObjectProperty.hom_ext _ ((congrArg (toQuot _).map z).trans (Functor.map_zero ..))

variable {Δ : Bed H 𝕋} {l : List (Deg H × Deg H)} {q : Deg H × Deg H} {h : Deg H}

theorem Stands.rows (s : Stands Γ Δ Q M W (stops l N) η) (fin : HasRows M) (mem : q ∈ l) (r : Runs Q N η m q) (le : n + (d + 2) ≤ N) (pos : 0 ≤ η) (m0 : 0 ≤ m) :
    ∃ 𝔸 : Axes (𝕐.all.deg H) d, 𝔸.h = q.1 ∧ ∀ k ∈ Set.Icc 1 n, Robustness.Ranks.koszulHomologyLength₃ 𝔸 (spaces fin) (k • q.1 + q.2) ≤ subquotientRuleConstant d * η ∧
      len ((spaces fin).obj (k • q.1 + q.2)) + subquotientRuleConstant d * η ≤ m + subquotientRuleConstant d * η := by
  obtain ⟨g, near⟩ := s.near
  have _ : HasLengths M := fun a => ⟨fin a⟩
  refine r.imp fun 𝔸 ⟨deg, r⟩ => ⟨deg, fun k ⟨one, _⟩ => (r k ⟨one, by omega⟩).imp (fun r => (Robustness.Values.flaw_spaces_le_flaw_top (M := M) 𝔸 _).trans ?_) fun r => add_le_add_left ?_ _⟩
  · have := (Products.Rough.submoduleKoszulLength_top_eq_sum_homology ..).trans_le (koszul_shadow (𝔸 := 𝔸) (a := k • q.1 + q.2) g near fun j _ => ⟨q, mem, k + j, ⟨by omega, by omega⟩, by rw [deg]; module⟩)
    grw [r] at this
    refine ((ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 this).trans_eq ?_
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal pos, ENNReal.toReal_ofReal (by positivity), subquotientRuleConstant]; simp; ring
  let a : stops l N := ⟨_, q, mem, k, ⟨one, by omega⟩, rfl⟩
  have := (ModuleCat.epi_iff_surjective _).2 (near a).1
  exact (len_toSpaces ..).trans_le (ENNReal.toReal_le_of_le_ofReal m0 ((imageLength_of_epi (g.app a)).ge.trans ((imageLength_le_src _).trans r)))

theorem Stands.covers (s : Stands Γ Δ Q M W (stops l N) η) (fin : HasRows M) (mem : (h, 0) ∈ l) (r : Runs Q N η m (h, 0)) (le : n + (d + 2) ≤ N) (pos : 0 ≤ η) (m0 : 0 ≤ m) {D}
    (small : AreSmall 𝕐 D ((n : ℝ)⁻¹ • h)) (sub : D ⊆ {W.1}) :
    Robustness.Values.Covers Δ D h n (subquotientRuleConstant d * η) (spaces fin) ∧ ∀ k ∈ Set.Icc 1 n, len ((spaces fin).obj (k • h)) + subquotientRuleConstant d * η ≤ m + subquotientRuleConstant d * η := by
  obtain ⟨𝔸, deg, rows⟩ := s.rows fin mem r le pos m0
  replace rows (k : ℕ) i := add_zero (k • h) ▸ rows k i
  obtain ⟨Z, ι, p, of, onto⟩ := s.onto
  obtain ⟨u, null⟩ := Robustness.Exact.exists_points (N := M) (Iso.refl (spaces fin))
  refine ⟨⟨⟨Z, ι, p ≫ u, of, fun k _ => (Rk.anti_right (Y' := (u.app (k • h)).hom.range) ?_).trans ((le_add_self.trans_eq (null _)).trans bot_le)⟩, ⟨𝔸, deg, (rows · · |>.1)⟩, small,
    fun g i _ _ => zero_spaces fin ((Subtype.ext (sub i) : g = W) ▸ s.kills ..)⟩, (rows · · |>.2)⟩
  rintro _ ⟨v, rfl⟩; exact (onto _ v).imp fun _ => congrArg (u.app _)

theorem error_comp {A B C : ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) (fin : elen B ≠ ⊤) (pos : 0 ≤ δ) (k : Function.Surjective g ∧ 𝔤 g.hom.ker ⊥ ≤ .ofReal δ) :
    error (f ≫ g) ≤ error f + 2 * δ := by
  have := (ModuleCat.epi_iff_surjective _).2 k.1
  have x := (imageLength_of_epi g).ge.trans (imageLength_le_src g)
  have y : erank f ≤ erank (f ≫ g) + .ofReal δ := by
    rw [erank_gauge, erank_gauge, ModuleCat.hom_comp, LinearMap.range_comp, Gauge.map_bot]; exact (Gauge.triangle ..).trans (add_le_add le_rfl k.2)
  replace y := ENNReal.toReal_le_add y (ne_top_of_le_ne_top fin (((erank_gauge _).trans_le ((Gauge.mono_left _ le_top).trans (elen_eq_top_bot _).ge)).trans x)) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal pos] at y
  unfold error; linarith only [y, ENNReal.toReal_mono fin x]

variable (𝕐 H) in
abbrev bare := Robustness.Values.kind 𝕐 H ∅

theorem Stands.casts (s : Stands Γ Δ Q M W (stops l N) η) {u} (mem : (h, u) ∈ l) (r : Runs Q N η m (h, u)) (le : n ≤ N) (pos : 0 ≤ η)
    (finite : ∀ {a}, a ∈ window (bare 𝕐 H) h n → elen (Q.obj a) ≠ ⊤) (z : Subring.center (𝕐.all.Alg H))
    (deg : z.1 ∈ 𝕐.all.deg H u) (loss : ∀ k ∈ Set.Icc 1 n, error (Q.act (k • h) (k • h + u) z) ≤ δ) : Casts Q (M.twist u) (bare 𝕐 H) h n (δ + 2 * ((d + 4) * η)) := by
  obtain ⟨g, near⟩ := s.near
  have row {a} (m : a ∈ window (bare 𝕐 H) h n) : ∃ k ∈ Set.Icc 1 N, a = k • h := m.imp fun k ⟨i, e⟩ => ⟨(Finset.mem_Icc.1 i).imp_right (·.trans le), e.resolve_right fun ⟨_, m, _⟩ => m⟩
  have on (a : window (bare 𝕐 H) h n) : a.1 + u ∈ stops l N := ⟨_, mem, (row a.2).imp fun _ => .imp_right fun e => by rw [e]⟩
  refine ⟨finite, ⟨fun a => Q.act a _ z ≫ g.app ⟨_, on a⟩, fun a b x m => ?_⟩, fun k i => ?_⟩
  · refine .trans ?_ ((congrArg (Q.act a _ z ≫ ·) (g.comm' ⟨_, on a⟩ ⟨_, on b⟩ x)).trans (Category.assoc ..).symm)
    rw [← Category.assoc, ← Category.assoc, ← act_comp Q m, ← act_comp Q (by rwa [add_sub_cancel_left]), Subring.mem_center_iff.1 z.2]
  replace i := Finset.mem_Icc.1 i
  exact (error_comp _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (r.choose_spec.2 k ⟨i.1, i.2.trans le⟩).2) (by positivity) (near _)).trans (add_le_add_left (loss k i) _)

theorem Stands.casts₀ (s : Stands Γ Δ Q M W (stops l N) η) (mem : (h, 0) ∈ l) (r : Runs Q N η m (h, 0)) (le : n ≤ N) (pos : 0 ≤ η)
    (finite : ∀ {a}, a ∈ window (bare 𝕐 H) h n → elen (Q.obj a) ≠ ⊤) : Casts Q M (bare 𝕐 H) h n (2 * ((d + 4) * η)) := by
  have := s.casts (δ := 0) mem r le pos finite 1 (SetLike.one_mem_graded _) fun k _ => by
    rw [add_zero, OneMemClass.coe_one, GrMod.act_one, error, imageLength_of_epi]; linarith only
  rwa [Robustness.Values.twist_zero, zero_add] at this

theorem IsKnown.window (k : IsKnown Γ Y X W S η) (am : IsAmple (𝕐.all.rich H) h) {a} : a ∈ window (bare 𝕐 H) h n → elen ((Y.mod X).obj a) ≠ ⊤ := by
  rintro ⟨j, -, rfl | ⟨_, ⟨⟩, -⟩⟩
  rw [Generic.Part.elen_mod_obj]; exact ne_top_of_le_ne_top (k.finite (j • h) (nsmul_mem am.nef j : _ ∈ (𝕐.all.rich H).nef)) ((Gauge.mono _ le_top bot_le).trans (elen_eq_top_bot _).ge)

theorem len_near {A B : Spaces 𝕋.base.Cᵐᵒᵖ} (f : A ⟶ B) : len A ≤ len B + isoError f ∧ len B ≤ len A + isoError f := by
  constructor <;> linarith only [isoError_eq f, rank_le_src f, rank_le_tgt f]
end

variable {ι : Type} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕐}

theorem rank_casts {h : ∀ i, Deg (H i)} {am : ∀ i, IsAmple (𝕐.all.rich (H i)) (h i)} {ρ : Ground H 𝕋 → ℝ}
    (rank : IsRank 𝒰 (L := fun i => stage (h := h i) (𝕋 i) (am i) (bare 𝕐 (H i))) n ρ) {M : Ground H 𝕋} {κ : ∀ i, Robustness.Ranks.Kind (𝕐.all.deg (H i))}
    {Q F : ∀ i, GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)}
    (fin : ∀ i, HasRows (F i)) (l : ∀ᶠ i in 𝒰, Casts (Q i) ((rowModuleFunctor _ _).obj (M i)) (κ i) (h i) n η ∧ Casts (Q i) (F i) (bare 𝕐 (H i)) (h i) n δ ∧
      ∀ k ∈ Set.Icc 1 n, len ((spaces (fin i)).obj (k • h i)) ≤ m) (le : η ≤ δ) : |ρ M - ρ (spaces <| fin ·)| ≤ 2 * (n * (n * δ)) := by
  have each i : ∃ (Z : _) (u : Z ⟶ M i) (v : Z ⟶ spaces (fin i)), Casts (Q i) ((rowModuleFunctor _ _).obj (M i)) (κ i) (h i) n η → Casts (Q i) (F i) (bare 𝕐 (H i)) (h i) n δ →
      ∀ k ∈ Finset.Icc 1 n, isoError (u.app (k • h i)) ≤ δ ∧ isoError (v.app (k • h i)) ≤ δ := by
    by_cases k : Casts (Q i) ((rowModuleFunctor _ _).obj (M i)) (κ i) (h i) n η ∧ Casts (Q i) (F i) (bare 𝕐 (H i)) (h i) n δ; swap; exact ⟨M i, 0, 0, fun a b => (k ⟨a, b⟩).elim⟩
    obtain ⟨f, small⟩ := k.1.near
    obtain ⟨Z, u, v, near⟩ := Casts.nearCommonModule_of_casts ⟨k.2.finite, f.mono fun _ => .imp fun _ => .imp_right (.imp_right fun ⟨_, m, _⟩ => m.elim), fun k i => (small k i).trans le⟩ k.2 nofun
      (hasRows_rowModule (M i)) (fin i) fun _ _ => ⟨nofun, nofun⟩
    refine ⟨Z, u ≫ (pointRowsModuleIso (M i)).inv, v, fun _ _ k m => (near k m).2.imp_left (le_of_eq_of_le ?_)⟩
    let e := (GrMod.eval _ _ (k • h i)).mapIso (pointRowsModuleIso (M i))
    rw [isoError_eq, isoError_eq]; exact congrArg₂ (_ + · - 2 * ·) (len_congr e) (rank_comp_mono _ e.inv)
  choose Z u v near using each
  replace near := l.mono fun i k => And.intro (near i k.1 k.2.1) k.2.2
  have x : Robustness.Ranks.IsFit 𝒰 (L := fun i => stage (𝕋 i) (am i) (bare 𝕐 (H i))) n Z := ⟨m + δ, near.mono fun i k j l =>
    ⟨by linarith only [(len_near ((v i).app (j • h i))).1, (k.1 j l).2, k.2 j (Finset.mem_Icc.1 l)], nofun⟩⟩
  have a := rank.near (η := n * δ) u x ⟨m + δ + δ, near.mono fun i k j l => ⟨by
      linarith only [(len_near ((v i).app (j • h i))).1, (len_near ((u i).app (j • h i))).2, (k.1 j l).1, (k.1 j l).2, k.2 j (Finset.mem_Icc.1 l)], nofun⟩⟩
    (near.mono fun i k => (Finset.sum_le_sum (k.1 · · |>.1)).trans (by simp))
  have b := rank.near (η := n * δ) v x ⟨m, near.mono fun i k j l => ⟨k.2 j (Finset.mem_Icc.1 l), nofun⟩⟩ (near.mono fun i k => (Finset.sum_le_sum (k.1 · · |>.2)).trans (by simp))
  exact (abs_sub_le ..).trans ((add_le_add ((abs_sub_comm ..).trans_le a) b).trans (two_mul _).ge)

theorem uniform_of {h Γ Δ} (u : IsUniform (H := H) (𝕋 := 𝕋) 𝒰 h n Γ) (l : ∀ᶠ i in 𝒰, ∀ a, (Δ i : Bed (H i) (𝕋 i)).R.dim a ≤ (Γ i).R.dim a ∧ ∀ v ω, Hall (Γ i).R a v ω → Hall (Δ i).R a v ω) :
    IsUniform 𝒰 h n Δ := u.imp fun _ u ω p => (u ω p).mono fun _ u => (u.and l).mono fun _ k x m => (k.1 x m).imp (k.2 _).1.trans ((k.2 _).2 _ _)

variable (𝒰) in
def Agrees (n K : ℕ) (h e W : ∀ i, Deg (H i)) (x ε : ℝ) (ρ ρ' : Ground H 𝕋 → ℝ) : Prop := ∀ ⦃M : Ground H 𝕋⦄ ⦃Γ η m⦄, 0 < η → IsUniform 𝒰 (h + e) n Γ →
  (∀ᶠ i in 𝒰, IsWide (h i) (e i) (W i) n η m (M i) K ∧ Robustness.Values.Covers (Γ i) {(W i).1} (h i + e i) n η (M i)) →
    |x * ρ (fun i => (M i).twist ((K + (2 * d + 3)) • e i)) - ρ' M| ≤ n * (η + ε * m)

variable (𝒰) in
def IsSmall (n : ℕ) (h : ∀ i, Deg (H i)) (D : ι → Set (P → ℝ)) (a : ℝ) (ρ : Ground H 𝕋 → ℝ) : Prop := ∀ ⦃M : Ground H 𝕋⦄ ⦃Γ η m⦄, 0 < η → IsUniform 𝒰 h n Γ →
  (∀ᶠ i in 𝒰, Robustness.Values.Covers (Γ i) (D i) (h i) n η (M i) ∧ ∀ k ∈ Set.Icc 1 n, len ((M i).obj (k • h i)) + η ≤ m) → |ρ M| ≤ n ^ 2 * (η + a * m)

variable {V : ∀ i, GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} {X Y : ∀ i, Generic.Part (V i)} {Γ : ∀ i, Bed (H i) (𝕋 i)} {h e W W' : ∀ i, Deg (H i)}
  {am : ∀ i, IsAmple (𝕐.all.rich (H i)) (h i)} {κ κ' : ∀ i, Robustness.Ranks.Kind (𝕐.all.deg (H i))} {ρ ρ' : Ground H 𝕋 → ℝ} {M M' : Ground H 𝕋} {J : ℕ}

set_option maxHeartbeats 800000 in
theorem Agrees.round {K x ε} {ag : ∀ i, IsAmple (𝕐.all.rich (H i)) (h i + e i)} (k : Agrees 𝒰 n K h e W x ε ρ ρ') (rank : IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (bare 𝕐 (H i))) J ρ)
    (rank' : IsRank 𝒰 (L := fun i => stage (𝕋 i) (ag i) (bare 𝕐 (H i))) J ρ') (le : J ≤ n ∧ n + (d + 2) ≤ N) (pos : 0 < η) (m0 : 0 ≤ m) (x0 : 0 ≤ x) (δ0 : 0 ≤ δ)
    (u : IsUniform 𝒰 (h + e) n Γ) (l : ∀ᶠ i in 𝒰, IsKnown (Γ i) (Y i) (X i) (W i) (stops (routes d K (h i) (e i)) N) η ∧
      (∀ q ∈ routes d K (h i) (e i), Runs ((Y i).mod (X i)) N η m q) ∧ IsConvex (e i).1 ∧ AreSmall 𝕐 {(W i).1} ((n : ℝ)⁻¹ • (h i + e i)))
    (loss : ∀ᶠ i in 𝒰, ∃ z : Subring.center (𝕐.all.Alg (H i)), z.1 ∈ 𝕐.all.deg (H i) ((K + (2 * d + 3)) • e i) ∧
      ∀ k ∈ Set.Icc 1 J, error (((Y i).mod (X i)).act (k • h i) (k • h i + (K + (2 * d + 3)) • e i) z) ≤ δ)
    (short : ∀ᶠ i in 𝒰, Casts ((Y i).mod (X i)) ((rowModuleFunctor _ _).obj (M i)) (κ i) (h i) J η) (long : ∀ᶠ i in 𝒰, Casts ((Y i).mod (X i)) ((rowModuleFunctor _ _).obj (M' i)) (κ' i) (h i + e i) J η) :
    |x * ρ M - ρ' M'| ≤ 2 * J ^ 2 * (x * δ + (x + 1) * (2 * (d + 4) * η)) + n * (subquotientRuleConstant d * η + ε * (m + subquotientRuleConstant d * η)) := by
  choose Δ F fin s using fun i => exists_stands (Γ i) (X i) (Y i) (stops (routes d K (h i) (e i)) N) (W i) pos.le
  have t0 : 0 < subquotientRuleConstant d * η := by unfold subquotientRuleConstant; positivity
  have wide : ∀ᶠ i in 𝒰, IsWide (h i) (e i) (W i) n (subquotientRuleConstant d * η) (m + subquotientRuleConstant d * η) (spaces (fin i)) K := l.mono fun i l =>
    ⟨am i, l.2.2.1, fun _ _ => zero_spaces _ ((s i l.1).kills ..), fun q mem => (s i l.1).rows (fin i) mem (l.2.1 q mem) le.2 pos.le m0⟩
  have main := k t0 (uniform_of u (l.mono fun i l => (s i l.1).less))
    (wide.and (l.mono fun i l => ((s i l.1).covers (fin i) (.head _) (l.2.1 _ (.head _)) le.2 pos.le m0 l.2.2.2 le_rfl).1))
  have a := rank_casts (m := m) rank' fin ((l.and (wide.and long)).mono fun i ⟨l, w, c⟩ => ⟨c, (s i l.1).casts₀ (.head _) (l.2.1 _ (.head _)) (by omega) pos.le (l.1.window (ag i)),
    fun k i => le_of_add_le_add_right (w.len_le k ⟨i.1, i.2.trans le.1⟩ (.inl rfl))⟩) (by rw [← sub_nonneg]; ring_nf; positivity)
  have b : |ρ M - ρ fun i => (spaces (fin i)).twist ((K + (2 * d + 3)) • e i)| ≤ _ := rank_casts (m := m) (F := fun i => (F i).twist ((K + (2 * d + 3)) • e i)) rank (fun i _ => fin i _)
    ((l.and (wide.and (short.and loss))).mono fun i ⟨l, w, c, z, deg, loss⟩ => ⟨c, (s i l.1).casts (.tail _ (.head _)) (l.2.1 _ (.tail _ (.head _))) (by omega) pos.le (l.1.window (am i)) z deg loss,
      fun k i => le_of_add_le_add_right (w.len_le k ⟨i.1, i.2.trans le.1⟩ (.inr rfl))⟩) (by rw [← sub_nonneg]; ring_nf; positivity)
  rw [abs_le] at main a b ⊢
  constructor <;> linarith only [main.1, main.2, a.1, a.2, mul_le_mul_of_nonneg_left b.1 x0, mul_le_mul_of_nonneg_left b.2 x0]

end FormsAsCovers.Summit.Prime.Rays
