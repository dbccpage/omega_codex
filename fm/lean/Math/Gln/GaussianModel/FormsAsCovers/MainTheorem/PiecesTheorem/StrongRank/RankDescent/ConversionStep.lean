import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.DeepComplexRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.CoveredModuleConversion

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link.Wide
open GaussianFoundations.Laurent (OpField)
open Summit.Model (blockRank)
open Products.Rough (HasLengths)
open Robustness.Link (kos gauge_le)
open Robustness.Exact (off)
open Robustness.Covers (Cvx)
open Transport (IsAmple)
open Transport.Frame (rowsOf)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors)

variable {P ι L : Type} [Divisors P] [OpField L] {d n k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {η δ : ℝ} {a h : Deg H}
  {M V : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)}

theorem ray_mono (l : k ≤ n) : ray h k ⊆ ray h n := Set.image_mono (Set.Icc_subset_Icc_right l)

theorem kos_twist (x : Fin k → _) (g) : kos Rk (M.twist g) x h a = kos Rk M x h (a + g) := by
  let f (r : Finset (Fin k) → Deg H) := letI D := Summit.Model.block M r r fun U T => (RamanujanBound.Koszul.coef x U T).1; Rk D.ker D.range
  exact congrArg f (funext fun U => add_right_comm a (U.card • h) g)

theorem Joins.across {T N S} (u : M ⟶ T) (v : N ⟶ T) (l : ∀ a ∈ S, off Rk (u.app a).hom ≤ .ofReal η ∧ off Rk (v.app a).hom ≤ .ofReal η) (η0 : 0 ≤ η) :
    Joins M V S η → Joins N V S (2 * η) := fun ⟨Z, f, g, k⟩ => by
  have comp {A B C : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} (f : A ⟶ B) (u : B ⟶ C) a : off Rk ((f ≫ u).app a).hom ≤ off Rk (f.app a).hom + off Rk (u.app a).hom := by
    rw [add_comm, off, off, off, add_add_add_comm]
    refine add_le_add ((Rk.triangle _ (f.app a).hom.ker _).trans (add_le_add (Rk.comap_le (f.app a).hom (u.app a).hom.ker ⊥) le_rfl)) ?_
    change Rk ⊤ ((u.app a).hom ∘ₗ (f.app a).hom).range ≤ _
    grw [Rk.triangle _ (u.app a).hom.range, LinearMap.range_comp]; nth_grw 2 [LinearMap.range_eq_map]; grw [Rk.map_le]
  obtain ⟨_, i, sub⟩ := exists_sub (M := Values.pair Z N) (fun a => ((Values.first ≫ f ≫ u).app a).hom.eqLocus ((Values.second ≫ v).app a).hom) fun a b x _ w e =>
    (Products.Rough.hom_act (Values.first ≫ f ≫ u) ..).trans ((congrArg _ e).trans (Products.Rough.hom_act (Values.second ≫ v) ..).symm)
  refine ⟨_, i ≫ Values.second, (i ≫ Values.first) ≫ g, fun a m => ?_⟩
  have key {A B C D : ModuleCat.{0} Lᵐᵒᵖ} (p : A ⟶ B) (q : A ⟶ C) (r : B ⟶ D) (s : C ⟶ D) (inj : ∀ x, p x = 0 → q x = 0 → x = 0) (e : ∀ y z, r y = s z ↔ ∃ x, p x = y ∧ q x = z) :
      off Rk p.hom ≤ off Rk s.hom := add_le_add (gauge_le Rk q.hom fun x z => ⟨((e _ _).2 ⟨x, z, rfl⟩).symm.trans (map_zero _), inj x z⟩)
    (gauge_le Rk r.hom fun y _ => ⟨trivial, fun ⟨z, k⟩ => ((e y z).1 k.symm).imp fun _ => And.left⟩)
  have inj x (p : (i.app a x).1 = 0) (q : (i.app a x).2 = 0) : x = 0 := (sub a).1 ((Prod.ext (y := 0) p q).trans (map_zero _).symm)
  have e y z := (SetLike.ext_iff.1 (sub a).2 (y, z)).symm.trans (exists_congr fun _ => Prod.ext_iff)
  rw [two_mul, ENNReal.ofReal_add η0 η0]
  exact ⟨(key _ ((i ≫ Values.first).app a) (v.app a) ((f ≫ u).app a) (fun x p q => inj x q p) fun y z => eq_comm.trans ((e z y).trans (exists_congr fun _ => and_comm))).trans
    ((comp ..).trans (add_le_add (k a m).1 (l a m).1)), (comp ..).trans (add_le_add ((key ((i ≫ Values.first).app a) ((i ≫ Values.second).app a) ((f ≫ u).app a) (v.app a) inj e).trans (l a m).2) (k a m).2)⟩

theorem blockRank_twists {α β : Type} [Fintype α] [Fintype β] (V : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) {u v g : Deg H} (e : v + u = g) (a : α → Deg H) (b : β → Deg H) (x) :
    blockRank ((V.twist u).twist v) a b x = blockRank (V.twist g) a b x := by
  have k (V : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) g (a : α → Deg H) (b : β → Deg H) : blockRank (V.twist g) a b x = blockRank V (a · + g) (b · + g) x := rfl
  simp only [k, add_assoc, e]

theorem ConstRankBounded.twist (f : ConstRankBounded V) (c : Cvx h) : ConstRankBounded (V.twist h) := fun _ k x => (reach_twist ..).trans_le (f (k.add c) x)

variable [NeZero d] {K : ι → Type} [∀ i, OpField (K i)] [∀ i, Algebra ℚ (K i)] {𝒵 𝒱 : ι → Set (Deg H)}

theorem deep_tw {𝒰} {h g : ι → Deg H} {c} {Q : ∀ i, (Y.all.axes H).Mod (K i)ᵐᵒᵖ} (q : AreDeep (H := fun _ => H) 𝒰 h 𝒵 𝒱 (fun _ => Y.all) Q) (am : ∀ i, IsAmple (Y.all.rich H) (h i))
    (dom : ∀ i, Covers.In c (h i) (g i)) : AreDeep (H := fun _ => H) 𝒰 h 𝒵 𝒱 (fun _ => Y.all) fun i => (tw _ _ (g i)).obj (Q i) := fun ε p => by
  filter_upwards [q _ (div_pos p (Transport.cost_twist_constant_pos d c)), self_mem_nhdsWithin] with θ k (z : 0 < θ)
  refine k.mono fun i ⟨k, le⟩ => have l := Generic.loose_tw (am i) k.loose (g i)
    ⟨⟨l.thick, fun _ m => Generic.kills_iff.1 (Tests.Mods.kills_twist_obj.2 (Generic.kills_iff.2 (k.kill _ m))), l.unit⟩, le_trans ?_ ((le_div_iff₀' (Transport.cost_twist_constant_pos d c)).1 le)⟩
  grw [Ranks.Kind.gauge, Ranks.Kind.gauge, Transport.thin_tw (A := Y.all.rich H) (am i).nef (dom i), Transport.size_tw (A := Y.all.rich H) (am i).nef (dom i), mul_add, mul_left_comm]

theorem deep_root {𝒰} {h : ι → Deg H} {Y : ι → X.Over} {Q : ∀ i, ((Y i).all.axes H).Mod (K i)ᵐᵒᵖ} (q : AreDeep (H := fun _ => H) 𝒰 h 𝒵 𝒱 (Y · |>.all) Q) :
    AreDeep (H := fun _ => H) 𝒰 h 𝒵 𝒱 (fun _ => X.self.all) fun i => (root (Y i) H).cx (Q i) :=
  fun ε p => (q ε p).mono fun _ k => k.mono fun _ k => ⟨Into.has_wideDirectImage _ k.1, (Into.gauge_wideDirectImage_le ..).trans k.2⟩

omit [NeZero d] in
theorem in_nsmul (c : Cvx h) (n : ℕ) : Covers.In n h (n • h) := .of (c.smul n.cast_nonneg).congr Cvx.zero.congr

theorem shades_self (Q : (Y.all.axes H).Mod Lᵐᵒᵖ) (η0 : 0 ≤ η) : Generic.IsNearIsoOnRows η (rowsOf Q) Q .univ {a | Transport.Frame.irreg Q a ≤ η} :=
  ⟨⟨fun _ => 𝟙 _, by simp⟩, fun _ m => ⟨by simpa [Generic.error, imageLength_of_mono, two_mul], m⟩⟩

variable {D : Scales ι (X.self.all.rich H)} {N : ℕ} {U : ∀ i, GrMod (X.self.all.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)}

theorem Scales.Reads.mono {x} (h : D.Reads η U x) (l : η ≤ δ) : D.Reads δ U x := h.imp fun _ => .imp fun _ => .imp_right fun k => k.mono fun _ ⟨⟨c, g, y⟩, n, e⟩ =>
  ⟨⟨c, g, fun j m => (y j m).trans l⟩, ⟨n.has, n.roof.mono l, fun j m => (n.irreg j m).trans l⟩, e⟩

theorem Kept.row (k : Kept Y D N 𝒵 𝒱) {i} : a ∈ D.rows i → Cvx a ∧ Cvx (Generic.reach d • D.h i - a) := fun ⟨j, l, e⟩ => by
  have s := k.suits i
  have p := s.nef.smul (sub_nonneg.2 (Nat.one_le_cast.2 (Finset.mem_Icc.1 l).1)); have q := s.nef.smul (sub_nonneg.2 (Nat.cast_le.2 (Finset.mem_Icc.1 l).2))
  obtain rfl | ⟨_, ⟨z, o, rfl⟩, rfl⟩ := k.kind i ▸ e
  exacts [⟨(p.add s.nef).congr, q.congr⟩, by rw [Tests.Cox.form_g]; exact ⟨(p.add (.of (s.pole z o).2)).congr, (q.add (.of (s.pole z o).1.1)).congr⟩]

theorem Kept.reads (k : Kept Y D N 𝒵 𝒱) {Q : ∀ i, (X.self.all.axes H).Mod (K i)ᵐᵒᵖ} (q : AreDeep (H := fun _ => H) D.𝒰 D.h 𝒵 𝒱 (fun _ => X.self.all) Q) (η0 : 0 ≤ η)
    (fin : ∀ i a, Cvx a → elen ((U i).obj a) ≠ ⊤) (s : ∀ᶠ i in D.𝒰, Generic.IsNearIsoOnRows η (U i) (Q i) {a | Cvx (Generic.reach d • D.h i - a)} (ray (D.h i) (Generic.reach d))) :
    D.Reads η U fun i => D.t i (Q i) := D.reads (by simpa only [Ranks.IsDeep, k.kind] using! q) η0
  (s.mono fun i s => ⟨fun a m => fin i a (k.row m).1, s.mono (fun _ m => (k.row m).2) (Set.image_mono fun _ => Finset.mem_Icc.1)⟩)

omit [NeZero d] in
theorem linked_mono [Fact (X.IsBig H)] {𝕋 : Summit.Near.EvenSiteBaseChange Y} {M} {F : 𝕋.base.flat.Mod H} {S : Products.GradedSubmodules F} (le : η ≤ δ) : Values.Linked h n η M S → Values.Linked h n δ M S :=
  .imp fun _ => .imp fun _ => .imp fun _ t n m => have t := t n m
    { t with old := by grw [t.old, le], new := t.new.trans le, onto := t.onto.trans le, sub := fun _ _ v m => by grw [t.sub v m, le] }

structure Meets [Fact (X.IsBig H)] {𝕋 : Summit.Near.EvenSiteBaseChange Y} (h : Deg H) (n : ℕ) (η : ℝ) (M V : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) [HasLengths M]
    {E : 𝕋.base.flat.Sheaf H} (S : Products.GradedSubmodules E.M) : Prop where
  link : ∃ δ ≤ η, Values.Converts h n δ ((M.twist ((d + 1) • h)).twist (1 • h)) S
  joins : Joins M V (ray h n) η
  flaw : ∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = h ∧ ∀ a ∈ ray h n, kos Rk M 𝔸.cen h a ≤ .ofReal η

set_option maxHeartbeats 600000 in
theorem exists_step (d k : ℕ) [NeZero d] : ∃ n : ℕ, ∃ C ≥ (1 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} [Fact (X.IsBig H.1)] {D : Scales ι (X.self.all.rich H)}
    {N 𝒵 𝒱 η x} {𝕋 : ι → Summit.Near.EvenSiteBaseChange Y} {M V : ∀ i, GrMod (Y.all.deg H) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} [∀ i, HasLengths (M i)]
    {V' : ∀ i, GrMod (X.self.all.deg H) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} {E : ∀ i, (𝕋 i).base.flat.Sheaf H} {S : ∀ i, Products.GradedSubmodules (E i).M},
    n ≤ N → Kept Y D N 𝒵 𝒱 → Mild (K := (𝕋 · |>.base.C)) D.𝒰 D.h 𝒵 𝒱 V → (∀ i, ConstRankBounded (V i)) → 0 < η → (∀ᶠ i in D.𝒰, Meets (D.h i) n η (M i) (V i) (S i)) → D.Reads η V' x →
    (∀ i {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s : β → α → _}, (∀ j l, s j l ∈ X.self.all.sec ↑(b j - a l)) →
      blockRank ((V i).twist ((2 * d + 3) • D.h i)) a b (fun j l => Y.all.of (b j - a l) (Diagonal.PartialClassEmbedding.ground Y (s j l))) = blockRank (V' i) a b fun j l => X.self.all.of (b j - a l) (s j l)) →
    ∃ (m : ι → _) (W : ∀ i, Weak.Rows _ _ (m i) _) (Ω : ∀ i, Tied (Products.GradedSubmodules.quot (S i)) (W i)),
      (∀ᶠ i in D.𝒰, ∀ a ∈ ray (D.h i) k, Tight ((Ω i).row (a + (d + 1) • D.h i)) (Mx.img ((W i).act (a + (d + 1) • D.h i) _ 1)) (C * η)) ∧
      ∀ φ : ∀ i, (𝕋 i).base.flat.C →+* (𝕋 i).base.flat.C, letI U i := (Cone.of Y.wide ((W i).map (φ i)) (Values.ample_nsmul (D.ample i) d.add_one_pos)).module
        Mild (K := (𝕋 · |>.base.flat.C)) D.𝒰 D.h 𝒵 𝒱 U ∧ ∃ y, D.Reads (C * η) (R := fun i => (𝕋 i).base.flat.Cᵐᵒᵖ) (byTerms <| U ·) y ∧ ∀ᶠ i in D.𝒰, |x i - y i| ≤ C * η := by
  obtain ⟨n, main⟩ := exists_reads d
  obtain ⟨c, c1, large⟩ := exists_ge_ge (1 : ℝ) ((2 ^ termComparisonBound d : ℕ) * (2 ^ (d + 1 + 1) + 1 : ℕ))
  obtain ⟨C, C1, l₁, l₂, l₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop ((4 * (d + 2) ^ (k + (d + 1) + 1) + 2 * (d + 5) : ℕ) : ℝ)).and
    ((eventually_ge_atTop (n * c)).and (eventually_ge_atTop (Generic.Scale.slack d * (n * c) + 1))))).exists
  obtain ⟨top, eq⟩ : ∃ top, n + k + 2 * termComparisonBound d + 2 * d + 2 = top := ⟨_, rfl⟩
  refine ⟨top + 1 + (d + 1), C, C1, fun {P ι} _ X Y H big D N 𝒵 𝒱 η x 𝕋 M V fin V' E S le kept mild fair pos meets reads same => ?_⟩
  have nef i := (kept.suits i).nef
  replace mild := (mild.twist nef (d + 1)).twist nef 1
  have up {i a} (m : a ∈ ray (D.h i) top) := ray_add (n := d + 1) (ray_add (n := 1) m le_rfl) le_rfl
  have _ i : HasLengths (((M i).twist ((d + 1) • D.h i)).twist (1 • D.h i)) := fun _ => fin i _
  choose m W Ω widens tight using fun i => mild.exists_widens (i := i) (((fair i).twist ((nef i).smul (d + 1).cast_nonneg).congr).twist (nef i).congr) (D.ample i)
    (Values.ample_nsmul (D.ample i) d.add_one_pos) pos.le (k + (d + 1)) (((M i).twist ((d + 1) • D.h i)).twist (1 • D.h i)) (S i)
  refine ⟨m, W, Ω, meets.mono fun i t a m => ?_, fun φ => ⟨(mild.twist nef _).wide big.out kept.suits fun i => widens i (φ i), ?_⟩⟩
  · have := tight i (t.link.elim fun _ k => linked_mono (by linarith only [k.1, pos]) (k.2.linked _ (by omega)))
      (((t.joins.twist _).twist _).mono (fun _ m => up (ray_mono (by omega) m)) le_rfl)
      (t.flaw.imp fun _ => .imp_right fun k a m => by rw [kos_twist, kos_twist]; exact k _ (up (ray_mono (by omega) m))) _ (ray_add m le_rfl)
    have l := mul_le_mul_of_nonneg_right l₁ pos.le
    exact ⟨this.1.trans l, this.2.trans l, this.3.trans l, this.4.trans (add_le_add le_rfl l)⟩
  refine (main (K := (𝕋 · |>.base.C)) (K' := (𝕋 · |>.base.flat.C)) (η := c * η) (by omega) big.out kept (mild.twist nef (d + 1)) (fun i => widens i (φ i)) (by positivity)
    (meets.mono fun i t a m => ?_) (reads.mono (le_mul_of_one_le_left pos.le c1)) fun i α β _ _ a b s k => .trans ?_ (same i k)).imp fun y k =>
      ⟨k.1.mono (by grw [← mul_assoc, l₂]), (k.2 η pos).mono fun _ k => k.trans (by linarith only [mul_le_mul_of_nonneg_right l₃ pos.le])⟩
  · refine t.flaw.elim fun 𝔸 k => (kos_axes _ 𝔸 k.1 fun j _ => ((t.joins.twist _).twist _).twist _ |>.kos_le (fun l _ => up (ray_add (ray_add (ray_add m le_rfl) le_rfl) (by omega))) ?_).trans
      (ENNReal.ofReal_le_ofReal (by grw [← mul_assoc, large]))
    rw [kos_twist, kos_twist, kos_twist]; exact k.2 _ (up (ray_add (ray_add m le_rfl) (by omega)))
  exact (blockRank_twists _ rfl ..).trans (blockRank_twists _ (by module) ..)

end FormsAsCovers.Summit.Prime.StrongRankDescent
