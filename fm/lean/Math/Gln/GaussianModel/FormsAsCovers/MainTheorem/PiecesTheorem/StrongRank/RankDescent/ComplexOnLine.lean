import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ProductTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link Robustness.Link.Wide
open GaussianFoundations.Laurent (OpField)
open Summit.Model (blockRank)
open Products.Rough (HasLengths)
open Robustness.Covers (Cvx)
open Robustness.Exact (off)
open Transport (IsAmple)
open Transport.Frame (rowModuleFunctor rowsOf irreg)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors)
open Diagonal.PartialClassEmbedding (groundMap)

variable {P ι : Type} [Divisors P] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {η : ℝ}

theorem exists_ground_axes (Y : X.Over) (am : IsAmple (X.self.all.rich H) h) : ∃ (𝔸 : Axes (X.self.all.deg H) d) (y : Fin (d + 1) → _), 𝔸.h = h ∧ Products.Lat.Divides Y y h (d • h.1) ∧
    ∀ (M : Y.Mod H) a, kos Rk ((groundMap Y H).res M) 𝔸.cen h a = Link.rowKoszulLength M y h a := by
  obtain ⟨y, chart, old⟩ := Diagonal.PartialClassEmbedding.exists_ground Y am.nef
  choose _ z mem e using old
  let w i : Subring.center X.self.Ring := ⟨z i, Subring.mem_center_iff.2 fun t => (GaussianFoundations.Laurent.UltraPower.map _ Y.change.hom).injective.comp_left (by
    change Diagonal.PartialClassEmbedding.ground Y _ = Diagonal.PartialClassEmbedding.ground Y _; rw [map_mul, map_mul, e, Subring.mem_center_iff.1 (y i).2])⟩
  refine ⟨Values.axesOf am w, y, rfl, Products.Spans.divides_of_isChart _ chart, fun M c => congrArg (fun D : Module.End _ _ => Rk D.ker D.range) (LinearMap.ext fun v => funext fun U =>
    (Products.Whole.diff_apply ..).trans (.trans (Finset.sum_congr rfl fun j o => congrArg _ ?_) (Products.Whole.diff_apply (M := M) ..).symm))⟩
  have key {a b} (k : b - a = h) : ((groundMap Y H).res M).act a b (X.self.all.of h (z j)) = M.act a b (Y.all.of h (y j)) := by
    have := (groundMap Y H).res_act (a := a) (b := b) M (k.symm ▸ mem j)
    rw [← map_sub, k] at this; rwa [← e]
  exact congr($(key (a := c + (U.erase j).card • h) (b := c + U.card • h) (by rw [← Finset.card_erase_add_one o]; module)) (v (U.erase j)))

theorem finite_rows {L : Type} [OpField L] (E : (Y.all.axes H).Mod Lᵐᵒᵖ) (a) : elen ((rowsOf E).obj a) ≠ ⊤ := ((inferInstance : HasLengths ((rowModuleFunctor _ _).obj (Language.Thick.coh 0 E))) a).1

theorem finite_quot {E : Y.Sheaf H} (S : Products.GradedSubmodules E.M) : HasLengths (Products.GradedSubmodules.quot S) := Values.hasLengths_quot

theorem ground_self (s) : Diagonal.PartialClassEmbedding.ground X.self s = s := funext fun n => congr($(GaussianFoundations.Laurent.UltraPower.map_id (F := X.F)) (s n))

theorem Joins.close {M : Y.Mod H} {_ : HasLengths M} {V Q n} (j : Joins ((groundMap Y H).res M) V (ray h n) η) (η0 : 0 ≤ η) {δ k} (l : δ ≤ η) (le : n ≤ k) :
    Values.IsClose h k δ M Q → Joins ((root Y H).map.res (rowsOf Q)) V (ray h n) (2 * η) := fun ⟨T, u, v, near⟩ => by
  obtain ⟨f, null⟩ := Exact.exists_points (N := M) (Iso.refl (Values.spaces M))
  let res {M N : Y.Mod H} (u : M ⟶ N) : (groundMap Y H).res M ⟶ (groundMap Y H).res N := ⟨u.app, fun _ _ _ => u.comm ..⟩
  refine (j.comp (res f) (𝟙 V) fun a _ => ⟨null a, by simp [off]⟩).across (res ((rowModuleFunctor _ _).map u)) (res ((rowModuleFunctor _ _).map v)) (Set.forall_mem_image.2 fun i m => ?_) η0
  have := near i (Finset.mem_Icc.2 ⟨m.1, m.2.trans le⟩)
  exact ⟨(off_map_app_eq_isoError u _).trans_le (ENNReal.ofReal_le_ofReal (this.1.trans l)), (off_map_app_eq_isoError v _).trans_le (ENNReal.ofReal_le_ofReal (this.2.1.trans l))⟩

theorem Kept.reads_root [NeZero d] {D : Scales ι (X.self.all.rich H)} {𝒵 𝒱} (k : Kept Y D N 𝒵 𝒱) {Z : ι → X.Over} {Q : ∀ i, (Z i).Cx H}
    (q : AreDeep (H := fun _ => H) D.𝒰 D.h 𝒵 𝒱 (Z · |>.all) Q) (η0 : 0 ≤ η) (l : ∀ᶠ i in D.𝒰, ∀ a ∈ ray (D.h i) (Generic.reach d), irreg (Q i) a ≤ η) :
    D.Reads η (fun i => (root (Z i) H).map.res (rowsOf (Q i))) fun i => D.t i ((root (Z i) H).cx (Q i)) :=
  k.reads (K := (Z · |>.C)) (deep_root q) η0 (fun i a _ => finite_rows (Q i) a)
    (l.mono fun i l => ((shades_self (Q i) η0).direct (root (Z i) H).proper.axes).mono (fun _ _ => trivial) l)

theorem meets_of [NeZero d] [Fact (X.IsBig H)] {𝕋 : Summit.Near.EvenSiteBaseChange Y} {L V : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (fin : HasLengths L) {M n} {E : 𝕋.base.flat.Sheaf H}
    {S : Products.GradedSubmodules E.M} (e : Values.spaces L ≅ M) (link : ∃ δ ≤ η, Values.Converts h n δ ((((rowModuleFunctor _ _).obj M).twist ((d + 1) • h)).twist (1 • h)) S) (j : Joins L V (ray h n) η)
    (flaw : ∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = h ∧ ∀ a ∈ ray h n, kos Rk L 𝔸.cen h a ≤ .ofReal η) : Meets h n η ((rowModuleFunctor _ _).obj M) V S :=
  let ⟨f, null⟩ := Exact.exists_points (N := L) e.symm
  ⟨link, j.comp f (𝟙 V) fun a _ => ⟨null a, by simp [off]⟩, flaw.imp fun 𝔸 => .imp_right fun k a m =>
    (kos_hom (η := 0) f 𝔸.cen fun _ _ => (null _).trans_le bot_le).2.trans (by simpa using k a m)⟩

theorem sum_up {w e y x q k l a b c C : ℝ} (m : w ∈ Set.Icc 0 1) (one : |e - y| ≤ a) (two : |l * x - k * (w * y)| ≤ |k| * b) (three : |q - x| ≤ c) (u : b + a ≤ C) (v : c ≤ C) :
    |l * q - k * (w * e)| ≤ (|k| + |l|) * C := by
  grw [show l * q - k * (w * e) = l * (q - x) + (l * x - k * (w * y)) - k * (w * (e - y)) by ring, abs_sub, abs_add_le, two, abs_mul, abs_mul, abs_mul, three,
    abs_of_nonneg m.1, m.2, one, one_mul, add_assoc, ← mul_add, u, v]
  exact le_of_eq (by ring)

structure IsNearAndNearlyRegular {H'} (T : PolarisedCircleProduct Y H H') (M : Y.Mod H) (V : GrMod (X.line.self.all.deg H') (ModuleCat.{0} Y.Cᵐᵒᵖ)) (p : Deg H') (S R : Set (Deg H')) (η : ℝ) : Prop where
  joins : Joins ((lined T).obj M) V S η
  flaw : ∃ 𝔸 : Axes (X.line.self.all.deg H') (d + 1), 𝔸.h = p ∧ ∀ a ∈ R, kos Rk ((lined T).obj M) 𝔸.cen p a ≤ .ofReal η

theorem IsNearAndNearlyRegular.mono {H'} {T : PolarisedCircleProduct Y H H'} {M V p S R S' R' δ} (k : IsNearAndNearlyRegular T M V p S R η) (s : S' ⊆ S) (r : R' ⊆ R) (l : η ≤ δ) : IsNearAndNearlyRegular T M V p S' R' δ :=
  ⟨k.1.mono s l, k.2.imp fun _ => .imp_right fun k a m => (k a (r m)).trans (ENNReal.ofReal_le_ofReal l)⟩

theorem IsNearAndNearlyRegular.kos_le {H'} {T : PolarisedCircleProduct Y H H'} {M V p b n ε c} (k : IsNearAndNearlyRegular T M V p (shortConvexRows h p (b + (d + 1 + 1))) (shortConvexRows h p b) η) (s : SmallSlopeLinePolarisation h p N ε) (am : IsAmple (X.line.self.all.rich H') p)
    (l : n + 2 * termComparisonBound (d + 1) ≤ b) (m : c ∈ shortConvexRows h p n) : kos Rk V am.axes.cen p c ≤ .ofReal ((2 ^ termComparisonBound (d + 1) : ℕ) * ((2 ^ (d + 1 + 1 + 1) + 1 : ℕ) * η)) :=
  k.2.elim fun 𝔸 r => kos_axes am 𝔸 r.1 fun _ o => have m := s.add_nsmul_mem_band ((Nat.add_le_add_left o _).trans l) m; k.1.kos_le (fun _ o => s.add_nsmul_mem_band (Nat.add_le_add_left o _) m) (r.2 _ m)

structure Second {H'} [Fact (X.line.IsBig H'.1)] (T : PolarisedCircleProduct Y H H') (u : Deg H) (p : Deg H') (n k : ℕ) (η : ℝ) {F : Y.Sheaf H} (S : Products.GradedSubmodules F.M)
    (M' : GrMod (X.line.self.all.deg H') (GenericFibreTheory.Rational.Spaces Y.line.Cᵐᵒᵖ)) {F' : (rooted Y.line).base.flat.Sheaf H'} (S' : Products.GradedSubmodules F'.M) (Q : (rooted Y.line).base.flat.Cx H') : Prop where
  iso : Nonempty ((twistedQuotientProduct T S u).twist (k • p) ≅ M')
  second : ∃ δ ≤ η, Values.Converts (𝕋 := rooted Y.line) p n δ ((((rowModuleFunctor _ _).obj M').twist ((d + 1 + 1) • p)).twist (1 • p)) S'
  close : ∃ δ ≤ η, @Values.IsClose _ _ _ _ _ _ p n δ ((Products.GradedSubmodules.quot S').twist ((d + 1 + 1) • p)) (fun _ => finite_quot S' _) Q

set_option maxHeartbeats 800000 in
theorem exists_second_step (d k : ℕ) [NeZero d] : ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {D : Scales ι (X.self.all.rich H)} {N n 𝒵 η x}
    {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {L V : ∀ i, GrMod (X.self.all.deg H) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} (fin : ∀ i, HasLengths (L i)) {M : Values.Ground (fun _ => H) 𝕋}
    {F : ∀ i, (𝕋 i).base.flat.Sheaf H} {S : ∀ i, Products.GradedSubmodules (F i).M} {Q : ∀ i, (𝕋 i).base.flat.Cx H}, b ≤ n → n ≤ N → Kept X.self D N 𝒵 (fun _ => ∅) →
    Mild (K := (𝕋 · |>.base.C)) D.𝒰 D.h 𝒵 (fun _ => ∅) V → (∀ i, ConstRankBounded (V i)) → 0 < η → D.Reads η (fun i => (V i).twist ((2 * d + 3 + k) • D.h i)) x →
    AreDeep (H := fun _ => H) D.𝒰 D.h 𝒵 (fun _ => ∅) (𝕋 · |>.base.flat.all) Q →
    (∀ᶠ i in D.𝒰, Joins (L i) (V i) (ray (D.h i) b) η ∧ ∃ 𝔸 : Axes (X.self.all.deg H) d, 𝔸.h = D.h i ∧ ∀ a ∈ ray (D.h i) b, kos Rk (L i) 𝔸.cen (D.h i) a ≤ .ofReal η) →
    (∀ᶠ i in D.𝒰, Nonempty ((Values.spaces (L i)).twist (k • D.h i) ≅ M i) ∧
      (∃ δ ≤ η, Values.Converts (D.h i) n δ ((((rowModuleFunctor _ _).obj (M i)).twist ((d + 1) • D.h i)).twist (1 • D.h i)) (S i)) ∧
      ∃ δ ≤ η, @Values.IsClose _ _ _ _ _ _ (D.h i) n δ ((Products.GradedSubmodules.quot (S i)).twist ((d + 1) • D.h i)) (fun _ => finite_quot (S i) _) (Q i)) →
    ∀ᶠ i in D.𝒰, |D.t i ((root _ H).cx (Q i)) - x i| ≤ C * η := by
  obtain ⟨b, C, one, step⟩ := exists_step d (Generic.reach d)
  obtain ⟨c, c0, large⟩ := exists_ge_ge (0 : ℝ) (Generic.Scale.slack d * (16 * C) + 1 + C)
  refine ⟨b + k + Generic.reach d, c, c0, fun {P ι} _ X H _ D N n 𝒵 η x 𝕋 L V fin M F S Q low high kept mild fair pos reads deep line chain => ?_⟩
  have l₁ : b ≤ n := le_of_add_le_left (le_of_add_le_left low)
  have l₂ := le_of_add_le_right low
  have r₂ : η ≤ 4 * (C * η) := by nlinarith only [one, pos]
  have r₃ := r₂.trans (le_mul_of_one_le_left (pos.le.trans r₂) one_le_two)
  replace step := step (M := fun i => (rowModuleFunctor _ _).obj (M i)) (S := S) (l₁.trans high) kept (mild.twist (kept.suits · |>.nef) k)
    (fun i => (fair i).twist (Values.convex_nsmul (kept.suits i).nef k)) pos ((chain.and line).mono fun i c => c.1.1.elim fun e =>
      meets_of (L := (L i).twist (k • D.h i)) (fun _ => fin i _) e (c.1.2.1.imp fun _ => .imp_right (·.mono l₁)) ((c.2.1.twist _).mono (fun _ m => ray_add m le_self_add) le_rfl)
        (c.2.2.imp fun _ => .imp_right fun l a m => (kos_twist ..).trans_le (l _ (ray_add m le_self_add)))) reads fun i _ _ _ _ _ _ _ _ => by
    simp only [ground_self]; exact blockRank_twists _ (add_smul ..).symm ..
  refine step.elim fun _ o => o.elim fun W o => o.elim fun Ω o => (o.2 fun _ => .id _).2.elim fun z r => ?_
  have joins := (chain.and o.1).mono fun i c =>
    have j := Tied.joins (F := Products.GradedSubmodules.quot (S i)) (fin := finite_quot (S i)) (S := ray (D.h i) (Generic.reach d)) (Values.ample_nsmul (D.ample i) d.add_one_pos) (Ω i) fun a m =>
      ⟨m.elim fun j e => e.2 ▸ Values.convex_nsmul (kept.suits i).nef j, c.2 a m⟩
    j.close (pos.le.trans r₂) (c.1.2.2.choose_spec.1.trans r₂) l₂ c.1.2.2.choose_spec.2
  filter_upwards [r.2, Joins.reads (fun i => by rw [kept.kind]; exact Set.image_empty _) (kept.reads_root deep (pos.le.trans r₃) (chain.mono fun i c => Set.forall_mem_image.2 fun j m =>
      let ⟨_, l, _, _, _, k⟩ := c.2.2; (k j (Finset.mem_Icc.2 ⟨m.1, m.2.trans l₂⟩)).2.2.trans (l.trans r₃))) (r.1.mono (by linarith only [r₂, pos])) joins (pos.le.trans r₃) pos] with i a b
  grw [abs_sub_le _ (z i), b, abs_sub_comm, a, ← large]; exact le_of_eq (by ring)

set_option maxHeartbeats 1600000 in
theorem exists_after (d k : ℕ) : ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H H'} [Fact (X.line.IsBig H'.1)] {D : Scales ι (X.line.self.all.rich H')} {N n 𝒵 δ η x}
    {Z : ι → X.Over} {T : ∀ i, PolarisedCircleProduct (Z i) H H'} {u : ι → Deg H} {V : ∀ i, GrMod (X.line.self.all.deg H') (ModuleCat.{0} (Z i).Cᵐᵒᵖ)} {M' Q F F' : ∀ i, _}
    {S : ∀ i, Products.GradedSubmodules (Summit.Model.Over.Sheaf.M (F i))} {S' : ∀ i, Products.GradedSubmodules (Summit.Model.Over.Sheaf.M (F' i))},
    (∀ᶠ i in D.𝒰, Second (T i) (u i) (D.h i) n k δ (S i) (M' i) (S' i) (Q i)) → δ ≤ η → b ≤ n → n ≤ N → Kept X.line.self D N 𝒵 (fun _ => ∅) →
    Mild (K := (Z · |>.C)) D.𝒰 D.h 𝒵 (fun _ => ∅) V → (∀ i, ConstRankBounded (V i)) → 0 < η → D.Reads η (fun i => (V i).twist ((2 * (d + 1) + 3 + k) • D.h i)) x →
    AreDeep (H := fun _ => H') D.𝒰 D.h 𝒵 (fun _ => ∅) (fun i => (rooted (Z i).line).base.flat.all) Q →
    (∀ᶠ i in D.𝒰, IsNearAndNearlyRegular (T i) ((Products.GradedSubmodules.quot (S i)).twist (u i)) (V i) (D.h i) (ray (D.h i) b) (ray (D.h i) b) η) →
    ∀ᶠ i in D.𝒰, |D.t i ((root _ H').cx (Q i)) - x i| ≤ C * η := by
  obtain ⟨b, C, C0, main⟩ := exists_second_step (d + 1) k
  refine ⟨b, C, C0, fun {P ι} _ X H H' _ D N n 𝒵 δ η x Z T u V M' Q F F' S S' chain le low high kept mild fair pos reads deep line => ?_⟩
  exact main (𝕋 := fun i => rooted (Z i).line) (L := fun i => (lined (T i)).obj ((Products.GradedSubmodules.quot (S i)).twist (u i))) (V := V) (M := M') (S := S')
    (fun i => @hasLengths_lined _ _ _ _ _ _ _ (T i) ((Products.GradedSubmodules.quot (S i)).twist (u i)) fun _ => finite_quot (S i) _) low high kept mild fair pos reads deep (line.mono fun _ k => ⟨k.1, k.2⟩)
    (chain.mono fun _ c => ⟨c.iso, c.second.imp fun _ => .imp_left le.trans', c.close.imp fun _ => .imp_left le.trans'⟩)

structure Chain [Fact (X.IsBig H)] {H'} [Fact (X.line.IsBig H'.1)] {𝕋 : Summit.Near.EvenSiteBaseChange Y} (T : PolarisedCircleProduct 𝕋.base.flat H H') (h : Deg H) (p : Deg H') (n k : ℕ) (η m : ℝ)
    (E : (Y.all.axes H).Mod 𝕋.base.Cᵐᵒᵖ) (M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)) {F : 𝕋.base.flat.Sheaf H} (S : Products.GradedSubmodules F.M)
    (M' : GrMod (X.line.self.all.deg H') (GenericFibreTheory.Rational.Spaces 𝕋.base.flat.line.Cᵐᵒᵖ)) {F' : (rooted 𝕋.base.flat.line).base.flat.Sheaf H'} (S' : Products.GradedSubmodules F'.M)
    (Q : (rooted 𝕋.base.flat.line).base.flat.Cx H') : Prop where
  irreg : ∀ a ∈ ray h n, irreg E a ≤ η
  first : Meets h n η ((rowModuleFunctor _ _).obj M) (rowsOf E) S
  ready : ∃ D B, ∃ δ ≤ η, IsReady ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) h D n δ m B
  second : Second T ((d + 1) • h) p n k η S M' S' Q

set_option maxHeartbeats 1000000 in
theorem exists_line (d : ℕ) : ∃ f : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p : Deg H'} {N n b ε η m} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y) (M : Y.Mod H),
    IsAmple (X.line.self.all.rich H') p → n ≤ N → b + f ≤ n → 0 ≤ η → ε * m ≤ η → (∃ D B, ∃ δ ≤ η, IsReady M h D n δ m B) → (∀ a, tame M a = ⊤) ∧ ∀ c : ℝ, f * 2 ≤ c →
      ∃ 𝔸 : Axes (X.line.self.all.deg H') (d + 1), 𝔸.h = p ∧ ∀ a ∈ shortConvexRows h p b, kos Rk ((lined (s.toCircleProduct T)).obj M) 𝔸.cen p a ≤ .ofReal (c * η) := by
  refine (exists_flaws (d + 1) (d + 1)).imp fun f flaws P _ X Y H H' h p N n b ε η m s T M am le room pos slight ⟨_, _, δ, small, r⟩ => ⟨(r.plain · |>.2), fun c large => ?_⟩
  obtain ⟨⟨𝔸, z, deg, div, eq⟩, _, mem, good⟩ := And.intro (exists_ground_axes Y.line am) r.rows
  refine ⟨𝔸, deg, fun a ⟨cv, j, l, e, short⟩ => (eq _ a).trans_le ((flaws s T le r.plain mem div good j l.1 ((Nat.add_le_add_right l.2 f).trans room) a cv (Subtype.ext e) short).trans ?_)⟩
  grw [small, slight, ← large, mul_assoc, ENNReal.ofReal_mul f.cast_nonneg, two_mul, ENNReal.ofReal_add pos pos, ENNReal.ofReal_natCast]

set_option maxHeartbeats 2000000 in
theorem exists_link (d k : ℕ) [NeZero d] : ∃ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} [Fact (X.IsBig H.1)] [Fact (X.line.IsBig H'.1)]
    {D₀ : Scales ι (X.self.all.rich H)} {D₁ : Scales ι (X.line.self.all.rich H')} {N t l₀ l₁ ε η m} (Λ : Lined Y D₀ D₁ N k t l₀ l₁) (s : ∀ i, SmallSlopeLinePolarisation (D₀.h i) (D₁.h i) N ε)
    {𝕋 : ι → Summit.Near.EvenSiteBaseChange Y} {T : ∀ i, ShiftRepresentation (𝕋 i).base.flat} (w : ∀ i, Wheel ((s i).toCircleProduct (T i)).toShiftRepresentation) {E M M' Q F F' : ∀ i, _} {S : ∀ i, Products.GradedSubmodules (Summit.Model.Over.Sheaf.M (F i))}
    {S' : ∀ i, Products.GradedSubmodules (Summit.Model.Over.Sheaf.M (F' i))}, (∀ᶠ i in D₀.𝒰, Chain ((s i).toCircleProduct (T i)) (D₀.h i) (D₁.h i) n k η m (E i) (M i) (S i) (M' i) (S' i) (Q i)) →
    n ≤ N → 0 < η → ε * m ≤ η → (∀ i, (kindOf Y.all (Λ.𝒵₀ i) {Λ.z}).Has (D₀.h i) (E i)) → AreDeep (H := fun _ => H) D₀.𝒰 D₀.h Λ.𝒵₀ (fun _ => {Λ.z}) (fun _ => Y.all) E →
    AreDeep (H := fun _ => H') D₀.𝒰 D₁.h Λ.𝒵₁ (fun _ => ∅) (fun i => (rooted (𝕋 i).base.flat.line).base.flat.all) Q → ∀ᶠ i in D₀.𝒰, |t i (fun c => (Q i).obj.chi (c - (2 * (d + 1) + 3 + k) • D₁.h i)) -
      l₀ * (width (s i).L (slopes (Λ.a i)) * D₀.t i ((root Y H).cx ((tw _ _ ((2 * d + 3) • D₀.h i)).obj (E i))))| ≤ (|l₀| + |l₁|) * (C * η) := by
  obtain ⟨⟨n₃, C₃, p₃, second⟩, ⟨n₂, C₂, p₂, round⟩, f, flaws⟩ := And.intro (exists_after d k) (And.intro (exists_round d k) (exists_line d))
  obtain ⟨b, b₂, b₃⟩ := exists_ge_ge (n₂ + 2 * termComparisonBound (d + 1)) n₃
  obtain ⟨n₁, C₁, p₁, first⟩ := exists_step d (b + (d + 1 + 1))
  obtain ⟨c₁, x₁, y₁⟩ := exists_ge_ge (4 * C₁) (f * 2)
  obtain ⟨c₂, x₂, y₂⟩ := exists_ge_ge c₁ ((2 ^ termComparisonBound (d + 1) : ℕ) * ((2 ^ (d + 1 + 1 + 1) + 1 : ℕ) * c₁))
  obtain ⟨n, l₁, l₂, l₃, l₄, l₅, l₆⟩ : ∃ n, n₁ ≤ n ∧ n₂ ≤ n ∧ n₃ ≤ n ∧ b + f ≤ n ∧ Generic.reach d + (2 * d + 3) ≤ n ∧ Generic.reach (d + 1) ≤ n :=
    ⟨n₁ + n₂ + n₃ + b + f + Generic.reach d + (2 * d + 3) + Generic.reach (d + 1), by clear * -; omega⟩
  obtain ⟨C, z₁, z₂⟩ := exists_ge_ge (C₂ * c₂ + C₁) (C₃ * (C₂ * c₂))
  have q₁ : 1 ≤ c₁ := by linarith only [x₁, p₁]
  have q₂ := q₁.trans x₂
  refine ⟨n, C, z₁.trans' (by positivity), fun {P ι} _ X Y H H' _ _ D₀ D₁ N t k₀ k₁ ε η m Λ s 𝕋 T w E M M' Q F F' S S' chain le pos slight has deep deep' => ?_⟩
  have r₁ : c₁ * η ≤ C₂ * (c₂ * η) := (mul_le_mul_of_nonneg_right x₂ pos.le).trans (le_mul_of_one_le_left (by positivity) p₂)
  have r₀ := (le_mul_of_one_le_left pos.le q₁).trans r₁
  have pos₂ : 0 < c₂ * η := by positivity
  choose V g hull same all using fun i => exists_lattice ((rowModuleFunctor _ _).obj (Language.Thick.coh 0 (E i)))
  have mild := mild_of_deep (K := (𝕋 · |>.base.C)) (fun i => ⟨Λ.low.suits i, _, (Λ.supportCondition i).1⟩) has deep (hull · · |>.1) same
  have reads := Λ.low.reads (K := (𝕋 · |>.base.C)) (U := fun i => (root Y H).map.res ((rowsOf (E i)).twist ((2 * d + 3) • D₀.h i)))
    (deep_root (deep_tw deep D₀.ample fun i => in_nsmul (Λ.low.suits i).nef (2 * d + 3))) pos.le
    (fun i _ _ => finite_rows (E i) _)
    (chain.mono fun i c => (((shades_self (E i) pos.le).twist _).direct (root Y H).proper.axes).mono (fun _ _ => trivial) fun _ m => c.irreg _ (ray_add m l₅))
  replace first := first (𝕋 := 𝕋) (M := fun i => (rowModuleFunctor _ _).obj (M i)) (S := S) (l₁.trans le) Λ.low mild.1 mild.2 pos (chain.mono fun i c =>
    ⟨c.first.link.imp fun _ => .imp_right (·.mono l₁), (c.first.joins.mono (ray_mono l₁) le_rfl).comp (𝟙 _) (g i) fun a _ => ⟨by simp [off], (hull i a).2⟩,
      c.first.flaw.imp fun _ => .imp_right fun k a m => k a (ray_mono l₁ m)⟩) reads fun i _ _ _ _ _ _ _ k =>
        (all i ..).trans (blockRank_res (root Y H).map ((rowsOf (E i)).twist ((2 * d + 3) • D₀.h i)) k).symm
  refine first.elim fun _ o => o.elim fun W o => o.elim fun Ω ⟨tight, wide⟩ => (wide fun _ => Values.regroupRingHom).elim fun wide o => o.elim fun y ⟨reads, one⟩ => ?_
  have line := (chain.and tight).mono fun i c =>
    have r := flaws (s i) (T i) _ (D₁.ample i) le l₄ pos.le slight c.1.ready
    have j := Tied.joins_long (fin := finite_quot (S i)) (S := shortConvexRows (D₀.h i) (D₁.h i) (b + (d + 1 + 1))) (Values.ample_nsmul (D₀.ample i) d.add_one_pos) (Ω i) (w i) r.1 fun a m =>
      ⟨m.1, c.2 _ (m.2.imp fun _ k => ⟨k.1, Subtype.ext k.2.1.symm⟩)⟩
    IsNearAndNearlyRegular.mk (j.mono le_rfl ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right x₁ pos.le))) (r.2 c₁ y₁)
  replace round := round (K := (𝕋 · |>.base.flat.C)) Λ s w (l₂.trans le) pos₂ wide (reads.mono (mul_le_mul_of_nonneg_right (by linarith only [x₁, x₂, p₁]) pos.le)) <|
    line.mono fun i l c m => (l.kos_le (s i) (D₁.ample i) b₂ m).trans (ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right y₂ pos.le]))
  refine round.2.elim fun x two => ?_
  rw [← Λ.filter] at chain deep' line
  have three := second (Z := (𝕋 · |>.base.flat)) (chain.mono fun _ => Chain.second) r₀ l₃ le Λ.high round.1 (fun i => (w i).constRankBounded_long fun c => ⟨Rk_ne_top (wide.space i c).fg_top _⟩)
    (pos.trans_le r₀) two.1 deep' (line.mono fun i l => l.mono ((ray_mono (le_add_right b₃)).trans (s i).ray_subset_band) ((ray_mono b₃).trans (s i).ray_subset_band) r₁)
  filter_upwards [one, two.2, three.filter_mono (congrArg Ultrafilter.toFilter Λ.filter).ge] with i one two three
  rw [← (root _ H').eulerChar_wideDirectImage (Q i), ← Λ.hilbert]
  exact sum_up width_mem one two three (by linarith only [mul_le_mul_of_nonneg_right z₁ pos.le]) (by linarith only [mul_le_mul_of_nonneg_right z₂ pos.le])

end FormsAsCovers.Summit.Prime.StrongRankDescent
