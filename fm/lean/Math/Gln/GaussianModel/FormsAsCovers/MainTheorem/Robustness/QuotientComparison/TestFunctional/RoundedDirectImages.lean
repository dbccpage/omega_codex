import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.RankHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.ModuleSequence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link.Wide
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset Generic Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open GaussianFoundations.Laurent (OpField)
open FormsAsCovers.Shear (tw)
variable {P ι : Type} [Divisors P] {d N : ℕ} [NeZero d] {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {h : ∀ i, Deg (H i)} {𝒵 𝒱 : ∀ i, Set (Deg (H i))} {η : ℝ}
  {K K' R : ι → Type} [∀ i, OpField (K i)] [∀ i, OpField (K' i)] [∀ i, Ring (R i)] [∀ i, BigLength (R i)]

open QuaternionForms Grand Grand.Variety in
def regular {A K : Type} [Ring A] [OpField K] {F : Tests.Filtration (convex P) d A} {H} (N : ℕ) (𝔹 : Axes (F.deg H) d) (V : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (η : ℝ) : Set (Deg H) :=
  {c | IsConvex c.1 ∧ ∀ b ∈ [𝔹.h, c], ∀ n ≤ N, kos Rk V 𝔹.cen 𝔹.h (b + n • 𝔹.h) ≤ .ofReal η}

section
variable {A : ι → Type} [∀ i, Ring (A i)] {F : ∀ i, Tests.Filtration (convex P) d (A i)}

variable (N 𝒰 h 𝒵 𝒱) in
structure AreBoundedUniformlyThick (V : ∀ i, GrMod ((F i).deg (H i)) (ModuleCat.{0} (K i)ᵐᵒᵖ)) : Prop where
  ample (i : ι) : IsAmple ((F i).rich (H i)) (h i)
  firm (i : ι) : IsFirm (h i) (𝒵 i) (𝒱 i) (V i)
  kill (i : ι) : ∀ z ∈ 𝒵 i, 0 ≤ z.1 ∧ Dom ((F i).rich (H i)) ((N : ℝ)⁻¹ • h i) z
  pole (i : ι) : ∀ z ∈ 𝒱 i, (IsConvex z.1 ∧ 0 ≤ z.1) ∧ IsConvex (h i - z).1
  bounded : ∃ m, ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, Summit.Model.dim (V i) (n • h i) ≤ m
  deep : ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, Loses (V i) (n • h i) (θ • h i) ε

variable (𝒰 h 𝒵 𝒱 F) in
def AreDeep (Q : ∀ i, ((F i).axes (H i)).Mod (R i)) : Prop :=
  ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰, (kindOf (F i) (𝒵 i) (𝒱 i)).Has (h i) (Q i) ∧ (kindOf (F i) (𝒵 i) (𝒱 i)).gauge (h i) θ (Q i) ≤ ε

end

variable (d) in
def Serves (T N : ℕ) : Prop := ∀ {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Ranks.Stage d} {V}, AreBoundedNearlySurjective (L := L) N 𝒰 V → ∀ (𝔸 : ∀ i, Axes (L i).𝒜 d) [∀ i, Same (L i).𝔸 (𝔸 i)],
  (∀ i, (𝔸 i).h = (L i).h) → ∃ Q : ∀ i, (L i).Cx, Ranks.IsDeep 𝒰 Q ∧ ∀ i, ∀ η ≥ 0, IsNearIsoOnRows (N * η) (V i) (Q i) {c | T • (L i).h - c ∈ (L i).A.nef}
    {c | c ∈ (L i).A.nef ∧ ∀ b ∈ [(L i).h, c], ∀ n ≤ N, Generic.koszul (𝔸 i) (V i) (b + n • (L i).h) ≤ .ofReal η}

variable (d) in
theorem eventually_serves (T) : ∀ᶠ N in atTop, Serves d T N := (exists_deep d T).mono fun _ k _ _ _ _ h 𝔸 _ e =>
  let ⟨Q, g, deep, near⟩ := k h 𝔸 e; ⟨Q, deep, fun i η p => ⟨g i, fun c m => near i c η m.1 p m.2⟩⟩

variable {T : ℕ} (serves : Serves d T N)

include serves in
theorem AreBoundedUniformlyThick.round [∀ i, Algebra ℚ (K i)] {A : ι → Type} [∀ i, Ring (A i)] {F : ∀ i, Tests.Filtration (convex P) d (A i)} [∀ i, (F i).IsWhole] {V}
    (k : AreBoundedUniformlyThick (F := F) (K := K) N 𝒰 h 𝒵 𝒱 V) (moves : ∀ i, Rate.Moves ((F i).deg (H i)) .univ)
    (central : ∀ i {U}, IsConvex U → ∃ z : Subring.center (A i), z.1 ∈ (F i).sec U ∧ IsUnit z.1) (𝔹 : ∀ i, Axes ((F i).deg (H i)) d) [∀ i, Same ((F i).axes (H i)) (𝔹 i)]
    (deg : ∀ i, (𝔹 i).h = h i) : ∃ Q, AreDeep (R := fun i => (K i)ᵐᵒᵖ) 𝒰 h 𝒵 𝒱 F Q ∧
      ∀ i, ∀ η ≥ 0, IsNearIsoOnRows (N * ((d + 2) * η)) (V i) (Q i) {c | IsConvex (T • h i - c).1} (regular N (𝔹 i) (V i) η) := by
  let L (i) : Ranks.Stage d := ⟨⟨(F i).rich (H i), ⟨(K i)ᵐᵒᵖ⟩⟩, moves i, h i, k.ample i, kindOf (F i) (𝒵 i) (𝒱 i)⟩
  have stout : AreBoundedNearlySurjective (L := L) N 𝒰 V := by
    refine ⟨fun i => (k.firm i).isWeak (k.ample i).nef (k.pole i · · |>.1) (central i), fun i => hasSkoda (F := F i),
      fun i => ⟨Set.forall_mem_image.2 fun z m => (k.kill i z m).2, Set.forall_mem_image.2 fun z m => (k.pole i z m).1.1⟩,
      fun i => Set.forall_mem_image.2 fun z m => (k.pole i z m).2, k.bounded, fun ε p => ?_⟩
    filter_upwards [k.deep ε p, self_mem_nhdsWithin] with θ l (z : 0 < θ)
    refine l.mono fun i l n m s => ?_
    have cv : IsConvex (n • h i).1 := nsmul_mem (k.ample i).nef n
    exact fun u o => le_add_self.trans ((l n m).kernelCokernelLength_le ((k.firm i).finite cv) ((k.firm i).finite (Divisors.add_mem cv (Divisors.smul_mem z.le (k.ample i).nef))) u o)
  obtain ⟨Q, deep, near⟩ := serves stout 𝔹 deg
  refine ⟨Q, deep, fun i η p => (near i ((d + 2) * η) (by positivity)).mono subset_rfl fun c m => ⟨m.1, fun b o n l => (koszul_le_kos (𝔹 i) (V i) _).trans ?_⟩⟩
  have := m.2 b (deg i ▸ o) n l
  rw [ENNReal.ofReal_mul' p]
  exact mul_le_mul' (by norm_cast) (le_of_eq_of_le (congrArg (fun g => kos _ _ _ _ (b + n • g)) (deg i).symm) this)

variable {X : Summit.Model P d} {Y : ι → X.Over} {V : ∀ i, GrMod ((Y i).all.deg (H i)) (ModuleCat.{0} (K i)ᵐᵒᵖ)} {W : ∀ i, GrMod ((Y i).wide.deg (H i)) (ModuleCat.{0} (K' i)ᵐᵒᵖ)}

section
variable (k : AreBoundedUniformlyThick (F := fun i => (Y i).all) N 𝒰 h 𝒵 𝒱 V) (w : ∀ i, Widens (V i) (W i)) (big : ∀ i, X.IsBig (H i)) (pos : ∀ i, 0 ≤ (h i).1)
include k w big pos

theorem AreBoundedUniformlyThick.wide : AreBoundedUniformlyThick (F := fun i => (Y i).wide) N 𝒰 h 𝒵 𝒱 W := by
  have cv (i) (n : ℕ) : IsConvex (n • h i).1 := nsmul_mem (k.ample i).nef n
  refine ⟨k.ample, fun i => (w i).isFirm (k.firm i) (big i) (k.ample i) (pos i) (k.kill i · · |>.1) (k.pole i · · |>.1), k.kill, k.pole,
    by simpa only [(w _).dim_eq (cv _ _)] using k.bounded, fun ε z => ?_⟩
  have l := k.deep _ (div_pos z three_pos)
  filter_upwards [l, (show Tendsto ((2 : ℝ) * ·) (𝓝[>] 0) (𝓝[>] 0) by simpa using Filter.TendstoNhdsWithinIoi.const_mul two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))).eventually l,
    self_mem_nhdsWithin] with θ x y (o : 0 < θ)
  filter_upwards [x, y] with i x y n m
  rw [two_mul, add_smul] at y
  exact mul_div_cancel₀ ε three_ne_zero ▸ (w i).loses (big i) (k.firm i).finite (cv i n) ((k.ample i).smul o) (smul_nonneg o.le (pos i)) (x n m) (y n m)

include serves in
theorem AreBoundedUniformlyThick.round_wide [∀ i, Algebra ℚ (K' i)] (𝔹 : ∀ i, Axes ((Y i).all.deg (H i)) d) [same : ∀ i, Same ((Y i).all.axes (H i)) (𝔹 i)] (deg : ∀ i, (𝔹 i).h = h i)
    (scalar : ∀ i j, (Y i).all.value ((𝔹 i).x j) ∈ Subring.center _) : ∃ Q, AreDeep (R := fun i => (K' i)ᵐᵒᵖ) 𝒰 h 𝒵 𝒱 (Y · |>.wide) Q ∧
      ∀ i, ∀ η ≥ 0, IsNearIsoOnRows (N * ((d + 2) * η)) (W i) (Q i) {c | IsConvex (T • h i - c).1} (regular N (𝔹 i) (V i) η) := by
  have each i : ∃ 𝔻 : Axes ((Y i).wide.deg (H i)) d, Same ((Y i).wide.axes (H i)) 𝔻 ∧ 𝔻.h = h i ∧ ∀ j, 𝔻.x j = ((Y i).constantSectionMap (H i)).alg ((𝔹 i).x j) := by
    let f := ((Y i).isProper_constantSectionMap (H i)).axes
    have am : IsAmple ((Y i).wide.rich (H i)) (h i) := k.ample i
    let 𝔻 := am.axesOf (f.ring <| (𝔹 i).x ·) (fun j => deg i ▸ f.mem _ _ ((𝔹 i).mem j)) fun j y => by
      have m := value_mem ((𝔹 i).mem j)
      have e := (congrArg f.ring (of_value ((𝔹 i).mem j)).symm).trans (((Y i).constantSectionMap (H i)).alg_of m)
      exact (congrArg (Commute · y) e).mpr (Subring.mem_center_iff.1
        (of_central (F := (Y i).wide) (v := (𝔹 i).h) (x := Summit.Model.Over.steadyCenter ⟨_, scalar i j⟩) (Summit.Model.Over.steady_mem m)) y).symm
    exact ⟨𝔻, IsAmple.same (𝔸' := 𝔻) am (fun j => _root_.FormsAsCovers.Summit.Model.pow_mem_trans f.central (((Y i).wide.axes (H i)).central j) (f.noZero j) fun l =>
      ((same i).left l).imp fun n m => by simpa only [map_pow, Ideal.map_span, ← Set.range_comp] using! Ideal.mem_map_of_mem f.ring m), rfl, fun _ => rfl⟩
  choose 𝔻 _ e x using each
  obtain ⟨Q, deep, near⟩ := (k.wide w big pos).round serves (fun _ => moves ..) (fun i _ => exists_central (Y i)) 𝔻 e
  refine ⟨Q, deep, fun i η p => (near i η p).mono subset_rfl fun c m => ⟨m.1, fun b o n l => ?_⟩⟩
  have eq := (e i).trans (deg i).symm
  have cv : IsConvex (𝔹 i).h.1 := deg i ▸ (k.ample i).nef
  rw [eq] at o
  rw [show b + n • (𝔻 i).h = b + n • (𝔹 i).h by rw [eq], (w i).kos_eq (k.firm i).finite eq (x i)
    (Divisors.add_mem ((List.mem_pair.1 o).elim (· ▸ cv) (· ▸ m.1)) (nsmul_mem (S := (convex P).Convex) cv n)) cv]
  exact m.2 b o n l

end

theorem AreDeep.into {Q} (q : AreDeep (R := R) 𝒰 h 𝒵 𝒱 (Y · |>.wide) Q) {Y₀ : ι → X.Over} (e : ∀ i, Into (Y i).wide (H i) (Y₀ i)) : AreDeep 𝒰 h 𝒵 𝒱 (Y₀ · |>.all) fun i => (e i).cx (Q i) :=
  fun ε p => (q ε p).mono fun θ k => k.mono fun i k => ⟨(e i).has_wideDirectImage k.1, ((e i).gauge_wideDirectImage_le _ θ).trans k.2⟩

variable {P₀ : Type} [Divisors P₀] {d₀ : ℕ} [NeZero d₀] {X₀ : Summit.Model P₀ d₀} {Y₀ : X₀.Over} {H₀ : (convex P₀).Convex} {ρ : P → P₀} {D : Generic.Scale ι (Y₀.all.rich H₀)} {z : Deg H₀}
  {B : ι → Deg H₀} (e : ∀ i, Proper Y₀ (Y i) ρ) (m : ∀ i, H₀.1 ∘ ρ ∈ Deg (H i)) [∀ i, Algebra ℚ (R i)] {Q : ∀ i, ((Y i).all.axes (H i)).Mod (R i)}

theorem AreDeep.above (q : AreDeep D.𝒰 h 𝒵 𝒱 (Y · |>.all) Q) (mem : ∀ i, (e i).deg (m i) (B i) ∈ 𝒵 i ∧ (e i).deg (m i) z ∈ 𝒱 i) : DeepAbove z D e m B h Q :=
  fun ε p => (q ε p).mono fun θ k => k.mono fun i k =>
    ⟨⟨k.1.thick, by rintro _ rfl; exact k.1.kill _ ⟨_, (mem i).1, rfl⟩, by rintro _ rfl; exact k.1.unit _ ⟨_, (mem i).2, rfl⟩⟩, k.2⟩

variable {e m} in
theorem _root_.FormsAsCovers.Summit.Robustness.Link.DeepAbove.reads (q : DeepAbove z D e m B h Q) (kind : ∀ i, D.κ i = Generic.kind Y₀ z (B i)) (pz : 0 ≤ z.1) (pB : ∀ i, 0 ≤ (B i).1) (pos : 0 ≤ η)
    {a : ∀ i, Deg (H i)} {V : ∀ i, GrMod ((Y i).all.deg (H i)) (ModuleCat.{0} (R i))}
    (dom : ∀ᶠ i in D.𝒰, IsAmple ((Y i).all.rich _) (h i) ∧ Dom ((Y i).all.rich _) (h i) ((e i).deg (m i) (D.h i)) ∧ Dom ((Y i).all.rich _) (h i) (a i))
    (near : ∀ᶠ i in D.𝒰, ∃ W T, IsNearIsoOnRows η (V i) (Q i) W T ∧ (∀ c ∈ D.rows i, (e i).deg (m i) c + a i ∈ W ∧ elen ((V i).obj ((e i).deg (m i) c + a i)) ≠ ⊤) ∧
      ∀ n ∈ Icc 1 (Generic.reach d₀), (e i).deg (m i) (n • D.h i) + a i ∈ T) :
    D.Reads η (fun i => ((e i).map (m i)).res ((V i).twist (a i))) fun i => D.t ((e i).cx (m i) ((tw _ _ (a i)).obj (Q i))) :=
  D.reads (q.cx kind pz pB dom) pos (near.mono fun i ⟨_, _, k, x, y⟩ =>
    ⟨(x · · |>.2), ((k.twist (a i)).direct ((e i).proper (m i)).axes).mono (fun c o => (x c o).1) (Set.forall_mem_image.2 y)⟩)

end FormsAsCovers.Summit.Robustness.Link.Wide
