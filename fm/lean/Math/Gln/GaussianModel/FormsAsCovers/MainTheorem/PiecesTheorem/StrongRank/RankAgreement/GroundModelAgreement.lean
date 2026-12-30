import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TwoModelBrackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Ram Generic Filter Finset Matrix Tests.Filtration
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
open Diagonal.PartialClassEmbedding (ground_mem)
open scoped NNReal ENNReal
local notation "Cvx" => Grand.Limit.IsConvex
variable {K₀ K₁ K P ι α β : Type} [OpField K₀] [OpField K₁] [OpField K] [Fintype α] [Fintype β] {𝓡 : Subring K₀} [Limit.Divisors P] {d N : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over}
  {H : (convex P).Convex} {n : Deg H → ℕ} {a b : Deg H} {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {u : ι → Deg H}

theorem value_alg {x} (m : x ∈ 𝕏.self.all.deg H a) : 𝕐.all.value ((intoGround 𝕐 H).map.alg x) = Diagonal.PartialClassEmbedding.ground 𝕐 (𝕏.self.all.value x) := by
  nth_rw 1 [← of_value m]; rw [Tests.Filtration.Map.alg_of _ (value_mem m)]; exact value_of (ground_mem 𝕐 (value_mem m))

def lowPart (Z : Generic.Part V) : Generic.Part (lowered V) := ⟨Z.row, fun _ _ _ m => by rw [act_lowered V m]; exact Z.keeps ((intoGround 𝕐 H).map.alg_mem _ _ m)⟩

theorem act_lowSum {x} (m : x ∈ 𝕏.self.all.deg H (b - a)) : (twists (lowered V) u).act a b x = (twists V u).act a b ((intoGround 𝕐 H).map.alg x) :=
  ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => congr($(act_lowered (a := a + u j) (b := b + u j) (x := x) V (by rwa [add_sub_add_right_eq_sub])) (v j)))

def lowSum (Z : Generic.Part (twists V u)) : Generic.Part (twists (lowered V) u) := ⟨Z.row, fun _ _ _ m => by rw [act_lowSum m]; exact Z.keeps ((intoGround 𝕐 H).map.alg_mem _ _ m)⟩

theorem part_ext {X Y : Generic.Part V} (e : X.row = Y.row) : X = Y := by cases X; cases Y; cases e; rfl

theorem lowSum_injective : Function.Injective (lowSum (V := V) (u := u)) := fun _ _ e => part_ext (congrArg Generic.Part.row e :)

theorem koszul_along {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r} (𝔸 : RamanujanBound.Axes 𝒜 r)
    {V W : RamanujanBound.GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {f : V ⟶ W} (inj : ∀ a, Function.Injective (f.app a).hom) (Y X : Generic.Part V) (a) :
    Generic.koszul 𝔸 (Y.mod X) a = Generic.koszul 𝔸 ((Y.map f).mod (X.map f)) a := by
  refine Summit.Strong.Defect.koszul_eq (RamanujanBound.GrMod.homMk (fun a => Generic.Part.step (f.app a) (Submodule.le_comap_map ..) (Submodule.le_comap_map ..)) fun a b s m => ?_)
    fun _ _ => ⟨Rk.eq_zero ?_, Rk.eq_zero ?_⟩
  · rw [Generic.Part.act_mod m, Generic.Part.act_mod m]; exact Generic.Part.hom_ext fun v _ => Subtype.ext (congrArg Submodule.Quotient.mk congr($(f.comm a b s) v))
  · rintro ⟨_, v, _, rfl⟩ e
    obtain ⟨w, m, e⟩ := (Submodule.Quotient.mk_eq_zero ((X.map f).row _)).1 (congrArg Subtype.val e)
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (inj _ e ▸ m))
  rintro ⟨_, _, ⟨v, m, rfl⟩, rfl⟩ -; exact ⟨⟨_, v, m, rfl⟩, rfl⟩

section
variable (𝕐) (𝔹 : Axes (𝕏.self.all.deg H) d) (fit : ∃ 𝔸 : Axes (𝕐.all.deg H) d, 𝔸.h = 𝔹.h ∧ 𝔸.x = ((intoGround 𝕐 H).map.alg <| 𝔹.x ·))

abbrev upAxes : Axes (𝕐.all.deg H) d := ⟨𝔹.h, ((intoGround 𝕐 H).map.alg <| 𝔹.x ·), fit.elim fun 𝔸 e => by simpa only [e] using 𝔸.mem,
  fit.elim fun 𝔸 e => by simpa only [e] using 𝔸.central, fit.elim fun 𝔸 e => by simpa only [e] using 𝔸.strong⟩

variable {𝕐 𝔹}

set_option synthInstance.maxHeartbeats 200000 in
theorem coef_up (U T) : (Koszul.coef (upAxes 𝕐 𝔹 fit).cen U T).1 = (intoGround 𝕐 H).map.alg (Koszul.coef 𝔹.cen U T).1 := by
  simp only [Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum]
  exact sum_congr rfl fun i _ => by split; exacts [(map_zsmul (intoGround 𝕐 H).map.alg _ (𝔹.x i)).symm, (RingHom.map_zero _).symm]

theorem koszul_lowPart (Y X : Generic.Part V) : koszul 𝔹 ((lowPart Y).mod (lowPart X)) a = koszul (upAxes 𝕐 𝔹 fit) (Y.mod X) a :=
  Runs.koszul_congr 𝔹 (lowered V) (lowPart Y) (lowPart X) a fun a b U T e => (congrArg (V.act a b) (coef_up fit U T)).trans (act_lowered V (e ▸ Robustness.Hodge.coef_mem ..)).symm

set_option maxHeartbeats 800000 in
theorem isSlim_low {w ε η m} {Y X : Generic.Part (twists V u)} : IsSlim 𝔹 w ε (lowSum Y) (lowSum X) η m ↔ IsSlim (upAxes 𝕐 𝔹 fit) w ε Y X η m := by
  let f : twists (lowered V) u ⟶ lowered (twists V u) := GrMod.homMk (fun _ => ModuleCat.ofHom .id) fun a b s m => by rw [act_lowSum m, act_lowered _ m]; rfl
  have same (Z : Generic.Part (twists V u)) : (lowSum Z).map f = lowPart Z := part_ext (funext fun _ => Submodule.map_id _)
  have key (Y X : Generic.Part (twists V u)) (a) : koszul 𝔹 ((lowSum Y).mod (lowSum X)) a = koszul (upAxes 𝕐 𝔹 fit) (Y.mod X) a := by
    rw [koszul_along (f := f) 𝔹 fun _ => Function.injective_id, same, same, koszul_lowPart fit]
  have le {x y z : ℝ≥0∞} (e : x = y) : x ≤ z ↔ y ≤ z := by rw [e]
  exact forall₂_congr fun t _ => ((le (key Y X _)).and .rfl).and ((le (key Y ⊥ _)).and (le (key X ⊥ _)))

def lowRank (ν : ℤˣ → Generic.Part (twists V u) → Generic.Part (twists V u) → ℝ) (s : ℤˣ) (Y X : Generic.Part (twists (lowered V) u)) : ℝ :=
  ν s (Function.invFun lowSum Y) (Function.invFun lowSum X)

theorem lowRank_eq {ν s} {Y X : Generic.Part (twists V u)} : lowRank ν s (lowSum Y) (lowSum X) = ν s Y X := by
  rw [lowRank, Function.leftInverse_invFun lowSum_injective, Function.leftInverse_invFun lowSum_injective]

theorem IsMeasure.lower {good : Generic.Part (twists V u) → Prop} {w ε ν} (h : IsMeasure (upAxes 𝕐 𝔹 fit) good w ε ν) :
    IsMeasure 𝔹 (∃ Z, good Z ∧ lowSum Z = ·) w ε (lowRank ν) := by
  constructor
  · rintro s _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩ ⟨Z, z, rfl⟩; simp only [lowRank_eq]; exact h.add s x y z
  · rintro s _ ⟨X, x, rfl⟩; exact lowRank_eq.trans (h.zero s x)
  · rintro s _ _ _ _ η ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩ ⟨X', x', rfl⟩ ⟨Y', y', rfl⟩; simp only [lowRank_eq]; exact h.near s x y x' y'
  · rintro _ _ η m ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; simp only [lowRank_eq, isSlim_low fit]; exact h.close x y

theorem groundPart_lowPart_eq_lowSum (h : Deg H) (j k) (Z : Generic.Part V) : home h j k (lowPart Z) = lowSum (home h j k Z) :=
  part_ext (funext fun _ => Submodule.ext fun _ => ⟨fun ⟨v, m, e⟩ => ⟨v, m, e⟩, fun ⟨v, m, e⟩ => ⟨v, m, e⟩⟩)

set_option maxHeartbeats 800000 in
theorem Yields.lower {j good w ε δ} {Y X : Generic.Part V} (h : Yields (upAxes 𝕐 𝔹 fit) j good w ε Y X δ) :
    Yields 𝔹 j (fun k T => ∃ Z, good k Z ∧ lowSum Z = T) w ε (lowPart Y) (lowPart X) δ := fun L => (h L).imp fun k h ν m bound => by
  have up {Z} (z : good k Z) : ∃ T, good k T ∧ lowSum T = lowSum Z := ⟨Z, z, rfl⟩
  have first : IsMeasure (upAxes 𝕐 𝔹 fit) (good k) w ε fun s Y X => ν s (lowSum Y) (lowSum X) := ⟨fun s _ _ _ x y z => m.add s (up x) (up y) (up z), fun s _ x => m.zero s (up x),
    fun s _ _ _ _ _ x y x' y' => m.near s (up x) (up y) (up x') (up y'), fun x y l p q k => m.close (up x) (up y) l p q ((isSlim_low fit).2 k)⟩
  rw [groundPart_lowPart_eq_lowSum, groundPart_lowPart_eq_lowSum]; exact h first fun _ _ _ _ x y l p q k => bound (up x) (up y) l p q ((isSlim_low fit).2 k)

end

variable {S : Acts 𝓡 𝕐 n} {S₀ : Acts 𝓡 𝕏.self n} {ψ : 𝓡 →+* K} {V₀ : GrMod (𝕏.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

variable (S S₀) in
def Acts.Lies : Prop := ∀ ⦃a b : Deg H⦄ ⦃s⦄, Cvx a.1 → Cvx b.1 → s ∈ 𝕏.self.all.sec ↑(b - a) → S₀ a b s = S a b (Diagonal.PartialClassEmbedding.ground 𝕐 s)

def Chart.HaveSameConvexRows (I₀ : Chart S₀ ψ V₀) (I : Chart S ψ V) (Z₀ : Generic.Part V₀) (Z : Generic.Part V) : Prop :=
  ∀ ⦃a : Deg H⦄ (p : Cvx a.1), (Z₀.row a).map (I₀.ι p) = (Z.row a).map (I.ι p)

theorem Chart.IsFull.range {I : Chart S ψ V} (h : I.IsFull) (p : Cvx a.1) : (I.ι p).range = Mx.img ((S a a 1).map ψ) := le_antisymm
  (by rintro _ ⟨v, rfl⟩; exact ⟨I.ι p v, by simpa using (I.comm p p (x := 1) (by rw [sub_self]; exact SetLike.one_mem_graded _) v).symm⟩) fun _ ⟨v, e⟩ => e ▸ h p v

variable (eq : Acts.Lies S S₀)

def Chart.lower (I : Chart S ψ V) : Chart S₀ ψ (lowered V) :=
  ⟨I.ι, I.inj, fun p q _ m v => by rw [act_lowered V m, eq p q (value_mem m), ← value_alg m]; exact I.comm p q ((intoGround 𝕐 H).map.alg_mem _ _ m) v⟩

theorem Chart.IsFull.lower {I : Chart S ψ V} (h : I.IsFull) : (I.lower eq).IsFull := fun p v => by rw [eq p p (𝕏.self.all.one_mem_sub _), RingHom.map_one]; exact h p v

variable {W : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)} {e : K₁ →+* K₀}

def Base.lower (B : Base S W e) : Base S₀ (lowered W) e := ⟨fun a b s => B.T a b (Diagonal.PartialClassEmbedding.ground 𝕐 s), B.I.lower fun _ _ _ _ _ _ => rfl,
  fun p q m => by rw [eq p q m]; exact B.eq p q (ground_mem 𝕐 m)⟩

variable (splits : Splits 𝓡) {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} {M₀ : GrMod (𝕏.self.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} {J : Chart S 𝓡.subtype M}
  {J₀ : Chart S₀ 𝓡.subtype M₀} {W₀ : GrMod (𝕏.self.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)} {B : Base S W e} {B₀ : Base S₀ W₀ e} {φ : Fresh S} {φ₀ : Fresh S₀}

theorem Chart.HaveSameConvexRows.proj {Z Z₀} (h : J₀.HaveSameConvexRows J Z₀ Z) (p : Cvx a.1) : J₀.proj splits Z₀ p = J.proj splits Z p := congrArg (fun U => (splits U).choose) (h p)

theorem Chart.HaveSameConvexRows.isFixed {Z Z₀} (h : J₀.HaveSameConvexRows J Z₀ Z) (same : φ₀.e = φ.e) (fix : φ.IsFixed J Z) : φ₀.IsFixed J₀ Z₀ := fun p _ T kill v m => by
  obtain ⟨w, n, e⟩ := (h p).le ⟨v, m, rfl⟩
  rw [same, ← e]; exact fix p T (fun v m => let ⟨w, n, e⟩ := (h p).ge ⟨v, m, rfl⟩; e ▸ kill w n) w n

include eq

theorem Chart.map_comap_eq_of_isFull (full : J.IsFull) (full₀ : J₀.IsFull) (p : Cvx a.1) (U) : (Submodule.comap (J₀.ι p) U).map (J₀.ι p) = (U.comap (J.ι p)).map (J.ι p) := by
  rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Chart.IsFull.range full, Chart.IsFull.range full₀, eq p p (𝕏.self.all.one_mem_sub _), RingHom.map_one]

theorem Chart.HaveSameConvexRows.up {Z Z₀} (h : B₀.I.HaveSameConvexRows B.I Z₀ Z) (full : J.IsFull) (full₀ : J₀.IsFull) : J₀.HaveSameConvexRows J (B₀.up J₀ Z₀) (B.up J Z) := fun _ p => by
  rw [Base.up, Base.up, Chart.row_special _ _ _ _ p, Chart.row_special _ _ _ _ p, h.proj splits_top p]; exact Chart.map_comap_eq_of_isFull eq full full₀ p _

theorem Chart.HaveSameConvexRows.odd {Z Z₀} (h : J₀.HaveSameConvexRows J Z₀ Z) (full : J.IsFull) (full₀ : J₀.IsFull) (same : φ₀.hom = φ.hom) : J₀.HaveSameConvexRows J (φ₀.part splits J₀ Z₀) (φ.part splits J Z) :=
  fun _ p => by rw [φ₀.row_part splits J₀ p, φ.row_part splits J p, h.proj splits p, same]; exact Chart.map_comap_eq_of_isFull eq full full₀ p _

set_option maxHeartbeats 800000 in
theorem Chart.HaveSameConvexRows.rank {X Y X₀ Y₀} (y : J₀.HaveSameConvexRows J Y₀ Y) (x : J₀.HaveSameConvexRows J X₀ X) {ρ : Rep K 𝓡} (I : Chart S ρ.ψ V) {a : α → Deg H} {b : β → Deg H} (p : ∀ i, Cvx (a i).1)
    (q : ∀ j, Cvx (b j).1) {s : α → β → _} (m : ∀ i j, s i j ∈ 𝕏.self.all.deg H (b j - a i)) :
    Rk (Generic.matrix (lowered ((J.special splits ρ I Y).mod (J.special splits ρ I X))) a b s).range ⊥ =
      Rk (Generic.matrix ((J₀.special splits ρ (I.lower eq) Y₀).mod (J₀.special splits ρ (I.lower eq) X₀)) a b s).range ⊥ := by
  have mat (Z : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) : Generic.matrix (lowered Z) a b s = Generic.matrix Z a b ((intoGround 𝕐 H).map.alg <| s · ·) :=
    congrArg LinearMap.pi (funext fun j => sum_congr rfl fun i _ => by rw [act_lowered Z (m i j)])
  rw [Prime.rank_mod _ _ a b m, mat, mat]
  refine (Prime.rank_mod _ _ a b fun i j => (intoGround 𝕐 H).map.alg_mem _ _ (m i j)).trans ?_
  simp only [fun i => J.row_special (X := Y) splits ρ I (p i), fun j => J.row_special (X := X) splits ρ I (q j), fun i => J₀.row_special (X := Y₀) splits ρ (I.lower eq) (p i),
    fun j => J₀.row_special (X := X₀) splits ρ (I.lower eq) (q j), y.proj, x.proj]; rfl

set_option maxHeartbeats 1600000 in
theorem Round.lower [HasStandard (𝕏.self.all.axes H)] {D : Scale ℕ (𝕐.all.rich H)} {D₀ : Scale ℕ (𝕏.self.all.rich H)} (link : D₀.Lies D) {K K' : Bool → ℕ → Type}
    [∀ b m, OpField (K b m)] [∀ b m, Algebra ℚ (K b m)] [∀ b m, OpField (K' b m)] [∀ b m, Algebra ℚ (K' b m)] {E : ∀ b, Generic.Weak N D.𝒰 fun m => D.stage (K b m)ᵐᵒᵖ m}
    {E₀ : ∀ b, Generic.Weak N D₀.𝒰 fun m => D₀.stage (K' b m)ᵐᵒᵖ m} {r : ℝ≥0} {F : ∀ b, Fibre (K := K b) e.range S D.𝒰 (E b).V (cond b r 1)}
    (F₀ : ∀ b, Fibre (K := K' b) e.range S₀ D₀.𝒰 (E₀ b).V (cond b r 1)) {ρ : ∀ b, (E b).FiniteModuleReading (reach d)} (ρ₀ : ∀ b, (E₀ b).FiniteModuleReading (reach d)) {𝔹 𝔹₀ good w ν ν₀} {ε l u L : ℝ}
    (h : Round splits J B F ρ 𝔹 good w ε l (φ.part splits J) u L ν) {down : Generic.Part W → Generic.Part W₀} (twins : ∀ Z, B₀.I.HaveSameConvexRows B.I (down Z) Z)
    (mono : ∀ {X Y}, down X ≤ down Y → X ≤ Y) (full : J.IsFull)
    (full₀ : J₀.IsFull) (same : φ₀.hom = φ.hom) (l0 : 0 ≤ l) (u0 : 0 ≤ u) (val : ∀ s Y X, ν₀ s (down Y) (down X) = ν s Y X)
    (ranks : ∀ b m {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α 𝓡), ((F₀ b).ρ m).rank T = ((F b).ρ m).rank T)
    (slim : ∀ {Y X η m}, IsSlim 𝔹₀ w ε (down Y) (down X) η m → IsSlim 𝔹 w ε Y X η m)
    (steady : ∀ b {Z}, good Z → (E b).Steady ((F b).parts splits J (φ.part splits J (B.up J Z)))) (keeps : ∀ x ∈ e.range, φ.e x ∈ e.range)
    (cen : ∀ i, ∃ z : Subring.center 𝕐.Ring, 𝕐.all.value (𝔹.x i) = z) (cv : Cvx 𝔹.h.1) (axes : ∀ b m, (E b).𝔹 m = 𝔹) (wide : N ≤ w) :
    Round splits J₀ B₀ F₀ ρ₀ 𝔹₀ (∃ Z, good Z ∧ down Z = ·) w ε l (φ₀.part splits J₀) u (L + l * (1 + u) * (2 * ((Scale.slack d + 6 * reach d ^ 2) * N))) ν₀ := by
  rintro _ _ η m ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩ le η0 m0 small reg₀ s
  have twin (Z) : J₀.HaveSameConvexRows J (φ₀.part splits J₀ (B₀.up J₀ (down Z))) (φ.part splits J (B.up J Z)) := ((twins Z).up eq full full₀).odd eq splits full full₀ same
  have reg (b) := And.intro (steady b x) <| And.intro (steady b y) <| And.intro (reg₀ b).2.2.1 <|
    show (E b).KoszulHomologyLE ((F b).parts splits J (φ.part splits J (B.up J Y))) ((F b).parts splits J (φ.part splits J (B.up J X))) (2 * ((cond b r 1 : ℝ≥0) * η)) from
      (eventually_all_finset _).2 fun t i => (Fibre.koszul_odd splits J B φ (F b) full keeps cen cv (mem_Icc.1 i).1 (pos_of_mul_pos_right (reg₀ b).2.2.1 zero_le_two)
        (slim small t (Icc_subset_Icc_right wide i)).1.1).mono fun m k => by rw [axes]; exact k
  have key (b) := link.across (R := fun m => (K b m)ᵐᵒᵖ) (R₀ := fun m => (K' b m)ᵐᵒᵖ) (ρ b) (ρ₀ b) (reg b) (reg₀ b) fun i α β _ _ p q t m => by
    have cv (x : window (D₀.κ i) (D₀.h i) (reach d)) : Cvx x.1.1 := (E₀ b).nef_window i x.2
    obtain ⟨T, -, e⟩ := J₀.exists_matrix splits (φ₀.part splits J₀ (B₀.up J₀ (down Y))) (φ₀.part splits J₀ (B₀.up J₀ (down X))) (cv <| p ·) (cv <| q ·) m
    simp only [gauge_eq]
    exact ⟨_, ((F b).ρ i).rank_ne_top T, (Chart.HaveSameConvexRows.rank eq splits (twin Y) (twin X) ((F b).I i) (cv <| p ·) (cv <| q ·) m).trans (e _ _ (Chart.IsFull.lower eq ((F b).full i))),
      (e _ _ ((F₀ b).full i)).trans (ranks b i T)⟩
  have last {x y x' y' v C : ℝ} (p : x' ≤ x + C * (2 * (r * η))) (q : y' ≤ y + C * (2 * (1 * η))) (k : l * (x + r * (u * y)) + r * v ≤ r * (L * η + m)) :
      l * (x' + r * (u * y')) + r * v ≤ r * ((L + l * (1 + u) * (2 * C)) * η + m) := by grw [p, q]; linarith only [k]
  rw [val]; exact last (key true s) (key false (-s)) (h x y (mono le) η0 m0 (slim small) reg s)

end FormsAsCovers.Summit.Prime.Strong
