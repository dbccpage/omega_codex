import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.SumOfTwistsGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Twist.PolynomialInTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.Descent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.CellDensity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)
open Summit.Generic (Scale)

variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)

structure IsBoundedField : Prop where
  within : N.Within A'
  out : ∃ (Φ : _) (j : Op A'.L →+* Up Γ.E), (∀ z, Φ (Prime.Yoneda.up Γ.j z) = N.Φ z) ∧ (∀ z, Φ (j z) = A'.ι z) ∧ Γ.Bounds j ∧ IsLocalRing (N := N) loc Φ

variable (T o) in
def AllFit : Prop := ∀ (E : Y.Sheaf H) (L : Flat fun _ => E.M), E.IsTidy (CategoryTheory.CategoryStruct.id E.M) →
  IsFit L T ∧ ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o) ∧ T.Full L (b + o) ∧ T.Generates L (b + o)

include N in
theorem allFit (h : T.HasPencils) (pencils : Γ.HasPencils) (legs : IsLeg X (T.deg (1, 0)).1 ∧ IsLeg X (T.deg (0, 1)).1) (big : X.IsBig H) {x : Fin 2 → _} {δ : Deg H}
    (slow : Lat.Divides Y.flat x (T.deg (0, 1)) δ) (c : IsConvex (o - T.deg 1).1) : AllFit o T := fun _ L tidy => ⟨isFit h pencils N.order legs tidy big, fun b p =>
  have k : IsConvex (b + o - T.deg 1).1 := add_sub_assoc b o _ ▸ p.add c
  ⟨h.ample tidy big L k, h.full tidy big L slow k, h.generates (v := 1) tidy big L one_pos one_pos k⟩⟩

variable (o) in
def AgreeOnGerms (D : Scale ℕ (Y.all.rich H)) (g : Deg H) (cost : ℝ) : Prop := ∀ ⦃E : Y.Sheaf H⦄ ⦃L : Flat fun _ => E.M⦄ ⦃a : Deg H⦄ ⦃k : Deg H → ℕ⦄
  ⦃R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)⦄ ⦃x : Fin (k a) → Op A.L⦄ (germ : Sites.Germ Γ R x), E.IsTidy (CategoryTheory.CategoryStruct.id E.M) →
    ∃ U₀ : Set Site, U₀.Countable ∧ ∀ V ⊇ U₀, V.Countable → ∀ {J₀ M} {C : Prime.Strong.Chart ((Sites.inner R).acts N.splits J₀) N.splits.ring.subtype M} {Z w},
      Gives C loc germ V Z w → 0 < w → ∀ {b : Deg H} {y I η}, IsInside (b - a) → Lat.Divides Y y g (d • g.1) → 0 ≤ I →
      (∀ e ≤ roundingFlawIndex d (twistCount d), w * genericSpanFlaw (Sites.inner R) V x y g (b + e • g) ≤ I) → cost * I < η →
      ∀ {K : Bool → ℕ → Type} [∀ e m, OpField (K e m)] [∀ e m, Algebra ℚ (K e m)] (ρ : ∀ e m, Prime.Strong.Rep (K e m) N.splits.ring) {W : ∀ e m, _}
        (chart : ∀ e m, Prime.Strong.Chart ((Sites.inner R).acts N.splits J₀) (ρ e m).ψ (W e m)),
        (∀ e m, (chart e m).IsFull ∧ (ρ e m).bot = ⊥ ∧ (ρ e m).top = ⊤ ∧ ∃ θ : _ →+* K e m, (ρ e m).ψ = θ.comp (N.splits.loc (cell e) m)) → ∀ {v : Bool → ℕ → ℝ},
        (∀ e, D.HasValues (R := fun m => (K e m)ᵐᵒᵖ) η (fun m => ((C.special N.splits.matrices (ρ e m) (chart e m) Z).mod ⊥).twist b) (v e)) →
        ∀ ε > 0, ∀ᶠ m in D.𝒰, |v true m - v false m| ≤ 2 * Scale.slack d * η + ε

omit [NeZero d] [Serves Y.C F] in
theorem Slant.exists_effective {Φ z z' : Deg H} {e u} (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T) (pos : 0 ≤ u) : ∃ k : ℕ, X.Effective (k • T.deg 1 - twists Φ z z' u).1 := by
  obtain ⟨p, eff⟩ := slant.siu_theorem (-u.1) (e * u.1 + 1) (by linarith)
  obtain ⟨k, l⟩ := exists_nat_ge (max (u.2.1 + p) (u.2.2 + (e * u.1 + 1)))
  obtain ⟨n, φ, same⟩ := legs k k
  exact ⟨k, ((eff.add (.of_convex (slant.isConvex (u := (0, k - _, k - _)) ⟨le_rfl, sub_nonneg.2 (le_of_max_le_left l),
    sub_nonneg.2 (le_of_max_le_right l)⟩))).add (.of_convex (Divisors.unit_mem (X.unit n φ)))).mono fun _ => le_of_eq (by rw [same, deg_diag]; simp [twists]; ring)⟩

def germWindow (d n : ℕ) [NeZero d] : ℕ := d + 2 + d + n + roundingFlawIndex d (twistCount d)

def agreementCostConst (d n : ℕ) [NeZero d] (cost : ℝ) : ℝ := Prime.Strong.roundCostBracketConst d n (d + 2) (germCostConst d (germWindow d n)) (2 * Scale.slack d * (|cost| + 1) + 1)

theorem exists_rows {E : Y.Sheaf H} {L : Flat fun _ => E.M} (start : IsConvex o.1) (g : ∀ a : Deg H, IsConvex a.1 → T.Generates L (a + o)) :
    ∃ k : Deg H → ℕ, Nonempty (∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)) :=
  ⟨_, ⟨fun a c => (N.nonempty_row (g a c) ((g a c).nonempty_ceil (c.add start) _).some).some⟩⟩

omit [NeZero d] in
theorem _root_.FormsAsCovers.Summit.Prime.Strong.Descent.val_sum {K : Type} [OpField K] {R : Prime.Inner Y H A} {J} {i : K →+* Op A.L} (δ : Prime.Strong.Descent R J i) (h) {u : ι → Deg H}
    (cv : ∀ j, IsConvex (u j).1) {s} (m : Prime.Joins a b s) (v) : A.ι.toRingHom.comp i ∘ ((δ.base h).sum cv).I.ι m.2 ((δ.ρ.twists u).step a b s v) =
      (R.sum h cv).farMat a b (QuaternionForms.move J s) *ᵥ A.ι.toRingHom.comp i ∘ ((δ.base h).sum cv).I.ι m.1 v := by
  rw [show QuaternionForms.move J s = (moveHom J <| s ·) from funext fun q => map_move (j := J) (fun s : _ → Y.Ring => s q) (fun _ _ => rfl) s]
  exact funext fun r => .trans (congrArg A.ι (.trans (congrFun (δ.val (m.twist (cv _)) (v _)) _) (congrFun (Prime.Strong.mul_flatten (fun j => R.act (a + u j) (b + u j) (moveHom J <| s ·))
    fun j => i ∘ δ.C.val (a := a + u j) (m.1.add (cv j)) (v j)) r).symm)) (A.ι.toRingHom.map_mulVec ..)

variable {Γ N loc A' cell}

set_option maxHeartbeats 1600000 in
theorem AgreeOnGerms.round_of [Summit.Generic.HasStandard (Y.all.axes H)] {Θ : Prime.Strong.Ray Y H n} {cost} (agree : AgreeOnGerms o Γ N loc cell Θ.D Θ.𝔹.h cost) {E : Y.Sheaf H}
    (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) {L : Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {C₀ : Type} [OpField C₀]
    {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter} {j : C₀ →+* Up Γ.E} {i : C₀ →+* UltraPower B.E tripleUltrafilter} {Q : Prime.Inner Y H A} {𝔸 : Prime.Strong.Acts N.splits.ring Y Q.n} {J D : Site ↪ Site}
    (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := i) (Q := Q) (Θ := 𝔸) (J₀ := J)) (ring : IsLocalRing (N := N) loc Φ) (holds : Sites.Holds Γ R j) (pencils : Γ.HasPencils) (fits : AllFit o T)
    (start : IsConvex o.1) (long : Summit.Generic.IsLong d (d + 2) n) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • Θ.Φ).1) {y} (div : Lat.Divides Y y Θ.𝔹.h (d • Θ.𝔹.h.1))
    (axes : ∀ i, Θ.𝔹.x i = Y.all.of Θ.𝔹.h (y i)) (tame : ∀ z, i z ∈ Set.range A.ι) (stable : ∀ (γ : 𝔖) z, γ • i z ∈ i.range) (fresh : Prime.Strong.Fresh 𝔸) (move : fresh.e = moveHom D)
    (rows : ∀ t ∈ B.rows, D t = t) (off : .range D ⊆ (N.site '' .range J)ᶜ) {V W} (C : Prime.Strong.Chart 𝔸 N.splits.ring.subtype V) (full : C.IsFull) (_ : HasLengths V)
    (inverts : Θ.pole.Inverts V) (base : Prime.Strong.Base 𝔸 W i) {good : _ → Prop} (kept : ∀ Z, good Z → (ℓ.coords base).Keeps J Z) {w : ℕ} (wide : germWindow d n ≤ w) (ε : ℝ) {l : ℝ}
    (l0 : 0 ≤ l) {K : Bool → ℕ → Type} [∀ e m, OpField (K e m)] [∀ e m, Algebra ℚ (K e m)] {M : ∀ e, Summit.Generic.Weak n Θ.D.𝒰 fun m => Θ.D.stage (K e m)ᵐᵒᵖ m}
    (G : ∀ e, Prime.Strong.Fibre (K := K e) i.range 𝔸 Θ.D.𝒰 (M e).V (cond e 1 1))
    (plain : ∀ e m, ((G e).ρ m).bot = ⊥ ∧ ((G e).ρ m).top = ⊤ ∧ ∃ θ : _ →+* _, ((G e).ρ m).ψ = θ.comp (N.splits.loc (cell e) m)) (ρ) (same : ∀ e m, (M e).𝔹 m = Θ.𝔹)
    (poles : ∀ e m, ∀ y ∈ insert ((M e).y m) (Θ.D.κ m).unit, Prime.Strong.IsPole 𝔸 y ∧ Θ.pole.Divides y) :
    Prime.Strong.Round (D := Θ.D) (K := K) (M := M) N.splits.matrices C base G ρ Θ.𝔹 good w ε l (fresh.part N.splits.matrices C) 1 (l * agreementCostConst d n cost) 0 := by
  obtain ⟨fit, ample⟩ := fits E L tidy
  have one : 1 ≤ germCostConst d (germWindow d n) := le_add_of_nonneg_right (by positivity)
  have inside : IsInside Θ.𝔹.h := Θ.ample.1
  refine Prime.Strong.round_of_twists _ _ _ G ρ long Θ.on.isPoly (plain · · |>.1) same (fun _ _ => fresh.mono _ _) l0 one fun Z₀ η good pos flaws => ?_
  obtain ⟨Z, x, g, trails, steady, t, t0, U, few, gives⟩ := ℓ.exists_trails ring pencils (ample · · |>.2.1) (ample · · |>.1) fit start full inverts eff holds tame stable fresh move rows off base
    (kept _ good) Θ.central inside (w := germWindow d n) pos fun t m => flaws t (Finset.Icc_subset_Icc_right wide m)
  replace trails := trails _ le_rfl
  obtain ⟨U', count, agree⟩ := agree g tidy
  refine ⟨Z, ⟨trails.1, fun t m => trails.2 t (Finset.Icc_subset_Icc_right le_self_add m), fun t m => trails.3 t (Finset.Ioc_subset_Ioc (Nat.le_succ _) le_self_add m)⟩,
    fun e m => (G e).steady _ _ ((M e).weak m) (poles e m · · |>.1) (steady _ (poles e m · · |>.2)), fun r m s large v values => ?_⟩
  rw [Finset.mem_Icc] at m
  have s0 : 0 < s := (mul_pos (one_pos.trans_le one) pos).trans_le large
  replace gives := gives (U ∪ U') Set.subset_union_left (few.union count)
  refine (agree _ Set.subset_union_right (few.union count) gives t0 (η := (|cost| + 1) * s) (inside.isInside_nsmul_sub_nsmul (s := d + 1) m.1) div s0.le (fun e le => ?_)
    (mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt (lt_add_one _)) s0) (G · |>.ρ) (fun e m => ((G e).I m).along ℓ.acts) (fun e m => 
      ⟨Prime.Strong.Chart.IsFull.along ((G e).full m) ℓ.acts, plain e m⟩) (v := v)
    (fun e => ?_) s s0).mono fun _ l => l.trans_eq (by ring)
  · rw [← add_nsmul]
    exact gives.germ_koszulLength_le div.mem axes inside.isConvex (inside.isInside_nsmul_sub_nsmul (by omega)) s0.le
      ((trails.3 _ (Finset.mem_Ioc.2 (by unfold germWindow; omega))).1.trans (ENNReal.ofReal_le_ofReal large))
  have eq := funext fun m => C.special_along N.splits.matrices ((G e).ρ m) ((G e).I m) ℓ.acts Z
  exact (congrArg (fun Z : ∀ m, Summit.Generic.Part ((M e).V m) => Θ.D.HasValues (R := fun m => (K e m)ᵐᵒᵖ) ((|cost| + 1) * s) (fun m => ((Z m).mod ⊥).twist (r • Θ.𝔹.h)) (v e)) eq).mpr
    ((values e).mono (le_mul_of_one_le_left s0.le (le_add_of_nonneg_left (abs_nonneg _))))

set_option maxHeartbeats 1600000 in
theorem AgreeOnGerms.round [Summit.Generic.HasStandard (Y.all.axes H)] [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
    {Θ : Prime.Strong.Ray Y H n} {cost}
    (agree : AgreeOnGerms o Γ N loc cell Θ.D Θ.𝔹.h cost) (field : IsBoundedField Γ N loc A') (pencils : Γ.HasPencils) (clears : T.Clears) (fits : AllFit o T) (big : X.IsBig H)
    (start : IsConvex o.1) (long : Summit.Generic.IsLong d (d + 2) n) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • Θ.Φ).1) {y} (div : Lat.Divides Y y Θ.𝔹.h (d • Θ.𝔹.h.1))
    (axes : ∀ i, Θ.𝔹.x i = Y.all.of Θ.𝔹.h (y i)) {V : Y.Mod H} (taut : Model.Over.IsTaut V) (reg : Model.Over.IsRegular V) {L₀ : Flat fun _ => V} {k : Deg H → ℕ}
    (R₀ : ∀ a : Deg H, IsConvex a.1 → N.Row L₀ (a + o) (k a)) {D : Deg H → Deg H} (eq : ∀ a, D a = a + b) (cb : IsConvex b.1) {f}
    (ready : ((Sites.inner R₀).along D eq cb).IsReady N.splits f Θ) {J E : Site ↪ Site} (fresh : Prime.Strong.Fresh (((Sites.inner R₀).along D eq cb).acts N.splits J))
    (move : fresh.e = moveHom E) (rows : ∀ t ∈ B.rows, E t = t) (off : .range E ⊆ (N.site '' .range J)ᶜ) {i : Op A'.L →+* Op A.L} (same : ∀ z, A.ι (i z) = A'.ι z)
    (δ : Prime.Strong.Descent ((Sites.inner R₀).along D eq cb) J i) (O : ∀ e, Prime.CellChoice f (cell e)) {u : ι → Deg H} (cv : ∀ j, IsConvex (u j).1) {w : ℕ} (wide : germWindow d n ≤ w)
    (ε : ℝ) {l : ℝ} (l0 : 0 ≤ l) : letI Q := (Sites.inner R₀).along D eq cb; letI M (e) := (O e).weak ((ready.sum cv).weak (cell e)) rfl
    ∀ G : ∀ e, Prime.Strong.Fibre (K := fun m => ((O e).𝕋 m).base.C) (A.ι.toRingHom.comp i).range ((Q.acts N.splits J).sum u) Θ.D.𝒰 (M e).V (cond e 1 1),
      (∀ e m, ((G e).ρ m).bot = ⊥ ∧ ((G e).ρ m).top = ⊤ ∧ ∃ θ : _ →+* _, ((G e).ρ m).ψ = θ.comp (N.splits.loc (cell e) m)) → ∀ ρ,
      Prime.Strong.Round (D := Θ.D) (K := fun e m => ((O e).𝕋 m).base.C) (M := M) N.splits.matrices ((Q.farChart N.splits J).sum cv) ((δ.base N.splits).sum cv) G ρ Θ.𝔹
        ((δ.ρ.twists u).Keeps Θ.pole) w ε l ((fresh.sum cv).part N.splits.matrices ((Q.farChart N.splits J).sum cv)) 1 (l * agreementCostConst d n cost) 0 := fun G plain ρ => by
  let Q := (Sites.inner R₀).along D eq cb
  have tight := Prime.isTaut_twists taut (u · + b)
  have tidy := tight.tidy (Prime.isRegular_twists reg (cv · |>.add cb))
  obtain ⟨⟨Φ, j, comp, val, bounds, ring⟩, ⟨-, ample⟩, _, suit⟩ := And.intro field.out (And.intro (fits _ (tight.flat big) tidy) ready.suit)
  obtain ⟨_, ⟨R⟩⟩ := exists_rows (E := tight.sheaf (Prime.isRegular_twists reg (cv · |>.add cb))) (L := tight.flat big) N start fun a c => (ample a c).2.2
  obtain ⟨ℓ⟩ := nonempty_likeness (J₀ := J) (e := A.ι.toRingHom.comp i) taut reg R₀ cv eq cb R field.within (Set.range_subset_iff.2 fun z => ⟨z, same z⟩) comp
    fun z => (val z).trans (same z).symm
  have regular : (Q.farCone J).IsRegular := (Prime.Inner.isRegular_near J suit.regular).map A.ι.toRingHom
  have := hasLengths_twists (M := (Q.farCone J).module) regular.finite u
  exact agree.round_of tidy ℓ ring (holds_of bounds clears comp field.within fun z => ⟨z, val z⟩) pencils fits start long eff div axes (fun _ => ⟨_, rfl⟩)
    (fun γ z => ⟨γ • z, (same _).trans ((map_smul A'.ι ..).trans (congrArg _ (same z).symm))⟩) (fresh.sum cv) move rows off ((Q.farChart N.splits J).sum cv)
    (Prime.Strong.Chart.IsFull.sum (Prime.Strong.Acts.Gives.full _) cv) this ((Prime.Inner.Poles.inverts (Φ := Θ.pole) J suit.pole.1 _).twists u) ((δ.base N.splits).sum cv)
    (good := (δ.ρ.twists u).Keeps Θ.pole) (fun _ good => ℓ.keeps _ fun a c s m v k => ⟨_, good.step m.mem v k, δ.val_sum N.splits cv m v⟩) wide ε l0 (K := fun e m => ((O e).𝕋 m).base.C)
    (M := fun e => (O e).weak ((ready.sum cv).weak (cell e)) rfl) G plain ρ (fun _ _ => rfl) fun _ m y k => let ⟨⟨_, a, b⟩, c⟩ := suit.units m y k; ⟨(Prime.Inner.Poles.isPole J a b).1.sum cv, c⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
