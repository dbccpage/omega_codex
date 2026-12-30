import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.StrongLifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.GroundRingBrackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.InvertedPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Existence

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Summit.Prime.Strong Rays
open GaussianFoundations.Laurent (Op OpHom)
open QuaternionForms (Rk)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Generic (kind reach)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)
open FormsAsCovers.Summit.Far.Lift (numbers huge)
open Split (nef_of)

local notation "Cvx" => Grand.Limit.IsConvex
local notation "late" => hyperfilter ℕ

variable {B : Ground} {P ν : Type} [Divisors P] {d N N' J : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν] {Q : Inner Y H A}
  {split : B.SplitsAt tripleUltrafilter} {deg : ν → Deg H} {F : Q.Folding deg} {p : Q.Poles split} {z W Φ g : Deg H} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

open Generic Robustness.Ranks in
theorem has_deeper {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} {a b : ℕ} (pos : 0 ≤ W.1) (le : a ≤ b) (has : (kind Y z (a • W)).Has g E) : (kind Y z (b • W)).Has g E :=
  ⟨has.thick, fun _ e => Set.mem_singleton_iff.1 e ▸ kills_iff.1 ((kills_iff.2 (has.kill _ rfl)).of_dvd
    ⟨_, ((Y.all.cox H).form_sub (g := a • W) (g' := b • W) (nsmul_nonneg pos _) (nsmul_le_nsmul_left pos le)).symm⟩), has.unit⟩

structure Sizes where
  (o T q K : ℕ)
  δ : ℝ

variable (I : Sizes) (row : Deg H) (Θ : Ray X.self H N) (Θ' : Ray X.self H N') (S : Setting p z W Φ g J)

def Setting.Sees (i : Bool) (h a b : Deg H) (n : ℕ) : Prop := ∃ v Ξ, IsCentre (S.R i) S.corner v I.o I.T I.q I.K S.x g h a Ξ I.δ ∧ ∀ k ≤ n, k • b ∈ Ξ

structure BracketHypotheses (K k j rim : ℕ) (r : ℕ × ℕ) (v e W' : Deg H) (σ : Y.Ring) (ℓ : ℝ) : Prop where
  same : Same (X.self.all.axes H) Θ.𝔹 ∧ Same (X.self.all.axes H) Θ'.𝔹
  nef : Cvx v.1 ∧ Cvx e.1 ∧ Cvx W'.1 ∧ Cvx row.1
  short (i) : ∀ j ∈ Icc 1 N, ∃ h, S.Sees I i h (j • Θ.𝔹.h + row) Θ.𝔹.h (d + 2)
  fine : ∀ y ∈ Icc (k + (d + 2)) rim, letI b := y • v + row; (∀ i, ∃ h, S.Sees I i h b Θ.𝔹.h (d + 2)) ∧ Interior.rank Q b b ≤ ℓ
  long : ∀ j ∈ Icc 1 N', ∃ h, S.Sees I true h (j • Θ'.𝔹.h + row) Θ'.𝔹.h (d + 2)
  size : ∀ j ∈ Icc 1 K, S.volume true (j • Θ'.𝔹.h + row) ≤ ℓ
  grid : ∀ s ∈ [(k + (d + 2), 1), (k + (d + 2), 0), (1, 1), ((0 : ℕ), k + (2 * d + 3))], IsAmple (Y.all.rich H) (s.1 • v + s.2 • e) ∧ ∀ y ∈ Icc (k + (d + 2)) r.1, ∀ x ∈ Iic r.2,
    letI b := y • v + x • e + row; (∃ h, S.Sees I true h b (s.1 • v + s.2 • e) (d + 2)) ∧ S.volume true b ≤ ℓ
  mem : σ ∈ Y.all.sec W'
  dies (s) : letI b := j • Θ.𝔹.h + row; NearlyAnnihilatesKer (steps d s • g + b) (steps d s • g + (b + W')) σ S.π I.δ

structure Values (c : B.Cell tripleUltrafilter) (t : Generic.Test (X.self.all.axes H)) (ε : ℝ) (o w : ℕ) (C ρ ρ₂ δ₂ : ℝ) (a : Bool → Deg H) (v : Bool → ℝ) (e u e' l : ℝ) where
  can : CanLift S.D.fits t ε
  ends (b) : S.Sees { I with δ := δ₂ } false g (a b) g (d + (numbers d).o)
  second (b) : ∀ᶠ m : ℕ in late, RoundingTestNear (kind X.self z (S.D.n' m • W)) (g + (S.D.w m + 1) • Φ) (((groundMap Y H).res (((S.R false).twist S.cv).module split c m)).twist (a b)) (t ·) ρ₂ (v b) e
  h : Deg H
  centre : S.Sees I true h row Θ'.𝔹.h (Generic.reach d) ∧ Cvx (h - Θ'.𝔹.h).1
  τ : Generic.Test (X.self.all.axes H)
  θ (m : ℕ) : (X.self.all.axes H).Mod (Op (c.Λ m).L)ᵐᵒᵖ → ℝ
  double : ∀ᶠ m : ℕ in late, RoundingTestNear (kind X.self z (S.D.n' m • W)) (h + (S.D.w m + 1) • Φ) (((groundMap Y H).res (((S.R true).twist S.cv).module split c m)).twist row) (θ m) ρ u e'
  doubles (m : ℕ) (V : Type) [Ring V] [Algebra ℚ V] [BigLength V] : letI s := (S.D.w m + 1) • Φ; ∀ Λ : Lifter S.T (kind X.self z (S.D.n' m • W)) (g + s) (numbers d).N (lengthOf (g + s) t ε ·) V,
    Λ.Doubles (X.self.all.rich H) (h + s) (kind X.self z (S.D.n m • W)) (τ ·) (θ m) (breadth d) o w C
  unit : ∀ y ∈ [z, Θ'.z], ∀ (n : ℕ) b, b - Θ'.𝔹.h ∈ (X.self.all.rich H).nef → IsUnitTest (X.self.all.rich H) (kind X.self y (n • W)) b τ
  supportCondition : Θ'.W = W
  ray (m : ℕ) : S.D.n' m ≤ Θ'.β * (m + 1) ∧ Θ'.D.h m = Θ'.𝔹.h + (S.D.w m + 1) • Φ
  pole : Θ'.z ≤ z ∧ Cvx (Φ - Θ'.z).1 ∧ 0 < l
  value (m : ℕ) {V : Type} [Ring V] [Algebra ℚ V] [BigLength V] {K : (X.self.all.axes H).Mod V} : (Θ'.D.κ m).Has (Θ'.D.h m) K → τ K = l * Θ'.D.t K

variable {I row Θ Θ' S} {t : Generic.Test (X.self.all.axes H)} {ε C η : ℝ} {c c' : B.Cell tripleUltrafilter} {Z : CountableRowsSections (Deg H) (X.self.all.Alg H) → Bool → c'.Sub}
  (L : S.Lifted F t ε I.o I.T I.q I.K C c c' Z) (pos : 0 < I.δ)

include pos

set_option maxHeartbeats 1600000 in
theorem BracketHypotheses.rooted {K n j rim r v e W' σ ℓ} (k : BracketHypotheses I row Θ Θ' S K n j rim r v e W' σ ℓ) (own : ∃ i, deg i = j • Θ.𝔹.h + row) (le : C * I.δ ≤ η ∧ 4 * I.δ ≤ η) :
    ∀ᶠ q in atTop, Edge.Rooted Θ Θ' K n j rim r (L.U q) row v e W' σ ℓ η := by
  obtain ⟨cv, ce, cw, co⟩ := k.nef
  have flat (𝔹) (_ : Same (X.self.all.axes H) 𝔹) {i a} : (∃ h, S.Sees I i h a 𝔹.h (d + 2)) →
      ∀ᶠ q in atTop, ∀ᶠ m in Θ.D.𝒰, Generic.koszul 𝔹 (Generic.lowered (L.U q m i).quot) a ≤ .ofReal η := fun ⟨_, _, _, centre, rows⟩ => by
    rw [Θ.on.filter]
    exact CountableRowsSections.swap ((L.reads i pos centre).mono fun m k => (k.flaw 𝔹 (x := 0) (by simpa using rows)).mono fun _ k => by rw [zero_add] at k; exact k.trans (ENNReal.ofReal_le_ofReal le.1))
  have size {a : Deg H} (cv : Cvx a.1) (l : Interior.rank Q a a ≤ ℓ) (m) (U V : Submodule (Op (c'.Λ m).L)ᵐᵒᵖ ((Q.module split c' m).obj a)) : Rk U V ≤ .ofReal ℓ :=
    (QuaternionForms.Rk.mono le_top bot_le).trans (((Generic.elen_eq_top_bot _).trans (gauge_eq ..)).ge.trans ((ENNReal.ofReal_toReal ((length_cone_module _ cv).trans_ne ENNReal.ofReal_ne_top)).ge.trans
      (ENNReal.ofReal_le_ofReal ((Q.dim_module split c' m cv).trans_le l))))
  have volume {a : Deg H} (cv : Cvx a.1) (l : S.volume true a ≤ ℓ) (n m) : Rk ⊤ ((L.U n m true).row a) ≤ .ofReal ℓ :=
    (gauge_eq ..).ge.trans ((Generic.Part.elen_mod_obj ⊤ (L.U n m true) a).ge.trans ((moduleLength_le_of_injective _ (Submodule.injective_subtype _)).trans
      ((L.size n m true a cv).trans (ENNReal.ofReal_le_ofReal l))))
  have t (s mem) := (Prime.Term.nonempty_scalars (Y := X.self) (k.grid s mem).1).some
  filter_upwards [(Finset.eventually_all _).2 fun y n => eventually_all.2 fun i => flat Θ.𝔹 k.same.1 ((k.fine y n).1 i),
    eventually_all.2 fun i => (Finset.eventually_all _).2 fun j n => flat Θ.𝔹 k.same.1 (k.short i j n), (Finset.eventually_all _).2 fun j n => flat Θ'.𝔹 k.same.2 (k.long j n),
    (List.finite_toSet _).eventually_all.2 fun s mem => (((Finset.eventually_all _).2 fun y i => (Finset.eventually_all _).2 fun x j =>
      flat _ (t s mem).same ((t s mem).deg.symm ▸ ((k.grid s mem).2 y i x j).1)).mono fun q k => (⟨_, (t s mem).deg, k⟩ : ∃ 𝔹 : Axes (X.self.all.deg H) d, 𝔹.h = s.1 • v + s.2 • e ∧
        ∀ y ∈ Icc (n + (d + 2)) r.1, ∀ x ∈ Iic r.2, ∀ᶠ m in Θ.D.𝒰, Generic.koszul 𝔹 (Generic.lowered (L.U q m true).quot) (y • v + x • e + row) ≤ .ofReal η))] with q fine short long grid
  refine ⟨(L.le q).2, eventually_all.2 fun i => (Finset.eventually_all _).2 (short i), (Finset.eventually_all _).2 fun y n => (eventually_all.2 (fine y n)).mono fun m l =>
      ⟨l, size (a := y • v + row) ((Products.Rough.convex_nsmul cv y).add co) (k.fine y n).2 m⟩, (Finset.eventually_all _).2 long,
    fun m j n => volume (a := j • Θ'.𝔹.h + row) ((Products.Rough.convex_nsmul (Weak.isConvex_of_ample Θ'.ample.1) j).add co) (k.size j n) q m, (List.finite_toSet _).eventually_all.2 fun s mem => ?_, ?_⟩
  · obtain ⟨⟨-, rows⟩, 𝔹, deg, flat⟩ := And.intro (k.grid s mem) (grid s mem)
    filter_upwards [(Finset.eventually_all _).2 fun y i => (Finset.eventually_all _).2 (flat y i)] with m flat
    refine ⟨𝔹, deg, ?_⟩
    rintro y x _ l rfl
    have i := mem_Icc.2 ⟨l.1, l.2.1⟩; have j := mem_Iic.2 l.2.2
    exact ⟨flat y i x j, (L.size q m true (y • v + x • e + row) (((Products.Rough.convex_nsmul cv y).add (Products.Rough.convex_nsmul ce x)).add co)).trans
      (ENNReal.ofReal_le_ofReal (rows y i x j).2)⟩
  obtain ⟨i, eq⟩ := own
  have key := L.map_act_row_le_four_mul q i cw k.mem pos
  rw [eq] at key
  exact Θ.on.filter ▸ (key k.dies).mono fun _ k => k.trans (ENNReal.ofReal_le_ofReal le.2)

set_option maxHeartbeats 1600000 in
theorem Values.roundingTestNear_of_values {o w D ρ ρ₂ δ₂ a v e u e' l} (k : Values I row Θ' S c t ε o w D ρ ρ₂ δ₂ a v e u e' l) (pole : p.Mem Θ'.z 1) (one : 1 ≤ D) (wide : o + (d + 3) * w + 3 ≤ I.K)
    (le : D * (C * I.δ) ≤ η ∧ η ≤ ρ ∧ (Generic.Scale.slack d * (2 * (d + 1)) + 3) * η ≤ ρ) (β : ℕ → Bounds (Deg H)) : ∀ᶠ n in atTop, ∀ᶠ m : ℕ in late,
      (β m).BoundedRoundingTestNear (Θ'.D.κ m) (Θ'.D.h m) ((Generic.lowered (L.U n m true).quot).twist row) (Θ'.D.t ·) η (u / (2 * (d + 1) * l)) ((ρ + e') / (2 * (d + 1) * l)) := by
  obtain ⟨⟨_, _, centre, rows⟩, (short : k.h - Θ'.𝔹.h ∈ (X.self.all.rich H).nef)⟩ := k.centre
  obtain ⟨less, (room : Φ - Θ'.z ∈ (X.self.all.rich H).nef), l0⟩ := k.pole
  have am : IsAmple (X.self.all.rich H) Θ'.𝔹.h := Θ'.ample.1
  refine CountableRowsSections.swap (((L.reads true pos centre).and k.double).mono fun m ⟨reads, worth⟩ => ?_)
  have cz := nsmul_mem (show Φ ∈ (X.self.all.rich H).nef from S.D.cvx)
  have small := Θ'.D.small m
  rw [Θ'.on.kind, k.supportCondition, (k.ray m).2] at small
  have sub := implies_factor (𝔸 := X.self.all.axes H) (kind X.self z (S.D.n' m • W)) ((X.self.all.cox H).form Θ'.z) ((X.self.all.cox H).form (z - Θ'.z))
  rw [(X.self.all.cox H).form_sub Θ'.le.1 less] at sub
  refine (reads.test (p := Θ'.𝔹.h) (κ := kind X.self Θ'.z ((Θ'.β * (m + 1)) • W)) one wide le.1 (k.unit _ (.head _) _ _ (nef_of (add_mem short (cz (S.D.w m + 1))))) (k.doubles m) (worth.mono le.2.1)
    (am.add (cz _)) (nef_of short) small (k.unit _ (.tail _ (.head _)) _ _ (nef_of (cz (S.D.w m + 1)))) rows
    (fun V _ _ _ => ⟨(sub V).1, fun _ _ has => has_deeper k.can.1.2 (k.ray m).1 ((sub V).2.1 _ _ has), rfl⟩)
    (fun _ e => e ▸ nef_of (b := Θ'.𝔹.h + (S.D.w m + 1) • Φ - Θ'.z) (add_mem (add_mem am.nef room) (cz (S.D.w m)))) (fun _ => isOnto_ground pole Θ'.le.1 _ _ _) (β m)).mono
    fun n key _ K cast near hold => ?_
  have value := k.value m near.1
  rw [Θ'.on.kind, k.supportCondition, (k.ray m).2] at cast near hold
  replace key := key cast near hold
  beta_reduce at key ⊢
  rw [value] at key
  rw [sub_div' (by positivity), abs_div, abs_of_pos (a := 2 * (d + 1) * l) (by positivity)]
  gcongr ?_ / _
  exact (congrArg _ (by ring)).trans_le (key.trans (add_le_add_left le.2.2 _))

omit pos in
variable (d) in
set_option maxHeartbeats 3200000 in
theorem exists_lift_le (o w J₀ : ℕ) {C₀ : ℝ} (one : 1 ≤ C₀) : ∃ K o₀ T q J : ℕ, AreSizes d K o₀ T q J ∧ (J₀ ≤ K ∧ K ≤ J) ∧ d + (numbers d).o + Generic.reach d ≤ K ∧
    ∀ (K₀ n k N N' : ℕ) [NeZero N] [NeZero N'], Generic.reach d ≤ K₀ + 2 * d + 2 ∧ K₀ + 2 * d + 2 ≤ n →
    ∃ j > 0, ∃ rim r₀ : ℕ, ∃ G₀ > (0 : ℝ), ∀ ℓ ≥ 0, ∀ α > 0, ∃ r T₁ : ℕ, ∃ γ₁ > 0, ∀ γ ∈ Set.Icc 0 1, ∀ C L l₀, ∀ ρ > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₂ > 0, ∀ᶠ δ₂ in 𝓝[>] 0, ∀ l ∈ Set.Icc 0 l₀,
    letI I : Sizes := ⟨o₀, T, q, K, δ⟩
    ∀ {B : Ground} {P ν ι : Type} [Divisors P] [Countable ι] {M} {X : Summit.Model P d} {Y : X.Over} {H} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window X.self H d} {R Q : Inner Y H A}
      {split} {first : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => first l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles split} {f} {Θ : Ray X.self H N} {Θ' : Ray X.self H N'}
      [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {E : (F.under (.root Y)).Term (p.under (.root Y)) (R.under (.root Y)) f Θ M}
      (along : IsAlong (R.under (.root Y)) (p.under (.root Y)) f Θ') {z W Φ g v e x W' σ 𝓑} {a : ℕ} {S : Setting p z W Φ g J} {V : Tuple A} {C₁} (τ : V.Test C₁) (O : Frame V) {𝒰 : Ultrafilter ι} {π}
      (h : 𝒰.map π = tripleUltrafilter) (c : B.Cell 𝒰) {s : Bool → Finset (Finset (Fin (d + 1)) × ν)} {row : Bool → Deg H} {G t ε val e₂ u e₁ l₁}, B.SplitsAt 𝒰 → V.ops = F.ops p →
      (∀ c U, V.IsTrue c U → E.tuple.IsTrue c U) → (∀ c, V.IsTrue c ⊤) → 0 < G → (K₀ + 2 * d + 2 ≤ M ∧ n ≤ a) ∧ j ≤ M → p.Mem Θ'.z 1 → R.IsLean 𝓑 → Edge.Fit Θ Θ' k v e →
      (∀ b, IsCut F (s b) (O.row b) ∧ ∀ i ∈ s b, first i.2 + #i.1 • (𝔸 i.2).h = row b) →
      (∀ c, ∃ (O : CellChoice f c) (ρ : (E.weak O).FiniteModuleReading (K₀ + 2 * d + 2)) (θ : _) (β : _), Nonempty (Edge.Gauged E O Θ' K₀ n k C l L γ x (a • x) θ) ∧ Nonempty (Edge.LongRayReadings c E along O K₀ β) ∧
        ∀ U Z, G * τ.t c U Z = -θ (ρ.mod (E.sub O Z) (E.sub O U))) → Edge.HasTinyBoundary X Θ.𝔹.h Θ.Φ (T₁ * a) x → Edge.Divided Q Θ.𝔹.h (j • Θ.𝔹.h + E.o) T₁ γ₁ x W' σ →
      BracketHypotheses I E.o Θ Θ' S K₀ k j rim (r₀, r) v e W' σ ℓ → Values I E.o Θ' S (c.along π h) t ε o w C₀ ρ ρ₂ δ₂ row val e₂ u e₁ l₁ →
      ∃ (c' : B.Cell 𝒰) (Z : _), c.Embeds c' ∧ V.IsLift c' h Z ∧ letI y (b) := #(s b) * (Interior.rank Q (row b) (row b) - S.length ε (row b) (val b) / (2 * (d + 1)))
        |O.tilt (c'.along π h) (Ground.Cell.limit Z) - (y true - O.l * y false)| ≤ (#(s true) + 4 * #(s false)) * ((ρ₂ + |ε| * e₂ / huge d) / (2 * (d + 1))) ∧
        G * τ.t (c'.along π h) ⊥ Z + l * ((u - (ρ + e₁)) / (2 * (d + 1) * l₁)) ≤ G * τ.t (c'.along π h) ⊥ ⊤ + (G₀ + n + C) * (γ * ℓ) + 2 * α := by
  obtain ⟨K, ⟨o₀, T, q, J, C₂, sizes, lifted⟩, wide, big, large⟩ := ((exists_lifted d).and ((eventually_ge_atTop (o + (d + 3) * w + 3)).and
    ((eventually_ge_atTop (d + (numbers d).o + Generic.reach d)).and (eventually_ge_atTop J₀)))).exists
  refine ⟨K, o₀, T, q, J, sizes.1, ⟨large, sizes.2⟩, big, fun K₀ n k N N' _ _ room => ?_⟩
  obtain ⟨j, j0, rim, r₀, E, E0, G₀, pos, brackets⟩ := Edge.exists_both d K₀ n k N N' room
  refine ⟨j, j0, rim, r₀, G₀, pos, fun ℓ ℓ0 α α0 => ?_⟩
  obtain ⟨r, T₁, γ₁, pos, brackets⟩ := brackets ℓ ℓ0 α α0
  refine ⟨r, T₁, γ₁, pos, fun γ γ0 C L l₀ ρ ρ0 => ?_⟩
  have tiny (x : ℝ) {ρ : ℝ} (p : 0 < ρ) : ∀ᶠ η in 𝓝[>] 0, x * η ≤ ρ := (((continuous_const_mul x).tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const (by simpa)
  obtain ⟨η, η0, brackets, k₁, k₂⟩ := (eventually_mem_nhdsWithin.and ((brackets γ γ0 C L l₀).and ((tiny E ρ0).and (tiny ((Generic.Scale.slack d * (2 * (d + 1)) + 3) * E) ρ0)))).exists
  filter_upwards [eventually_mem_nhdsWithin, tiny C₂ η0, tiny 4 η0, tiny (C₀ * C₂) (mul_pos E0 η0)] with δ δ0 l₁ l₂ l₃ ρ₂ pos
  rw [mul_assoc] at k₂ l₃
  filter_upwards [eventually_mem_nhdsWithin, tiny C₂ pos, tiny ((1 + (∑ n, |((numbers d).z n).re|) / huge d) * C₂) pos] with δ₂ pos l₄ l₅
  intro l l0 B P ν ι _ _ M X Y H A _ _ 𝔸 R Q split first F p f Θ Θ' _ _ E along z W Φ g v e x W' σ 𝓑 a S V _ τ O 𝒰 π h c s row G t ε val e₂ u e₁ _ splits ops same top G0 room pole lean fit cut gauges
    rim divided plan values
  obtain ⟨c', Z, embeds, lift, ⟨Λ⟩⟩ := lifted S values.can h splits ops c
  have isTrue (n i) : V.IsTrue (c'.along π h) (Z n i) := (lift n i).2.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1.along h, k.2.2.2⟩
  obtain ⟨out, read, θ, β, ⟨gauged⟩, ⟨readings⟩, eq⟩ := gauges (c'.along π h)
  choose _ _ centre rows using values.ends
  obtain ⟨i, own, -⟩ := E.rows j (mem_Icc.2 ⟨j0, room.2⟩)
  obtain ⟨y, rooted, worth, len⟩ := ((BracketHypotheses.rooted (I := ⟨o₀, T, q, K, δ⟩) Λ δ0 plan ⟨(∅, i), by simpa using own⟩ ⟨l₁, l₂⟩).and
    ((Values.roundingTestNear_of_values (I := ⟨o₀, T, q, K, δ⟩) Λ δ0 values pole one wide ⟨l₃, k₁, k₂⟩ β).and
      (eventually_all.2 fun b => Λ.eventually_len (δ := δ₂) pos (centre b) (fun n m => ⟨m.trans (le_self_add.trans big), rows b n m⟩) ((values.second b).mono fun _ k => k.mono l₄)))).exists
  obtain ⟨edge, round⟩ := brackets l l0 read room.1 lean fit gauged readings rim divided (same _ _ (top _)) (same _ _ <| isTrue y ·) (Λ.ext y) rooted (Θ.on.filter ▸ worth)
  refine ⟨c', _, embeds, lift y false, Λ.abs_tilt O cut fun b => (len b).mono fun _ k => k.trans (by grw [liftLengthError, ← sum_mul, ← l₅]; exact le_of_eq (by ring)), ?_⟩
  rw [sub_div]
  linarith only [mul_le_mul_of_nonneg_left (Λ.test_le τ (isTrue y) (top _)) G0.le, (abs_le.1 edge).2, (abs_le.1 round).1, eq (Z y false) (Z y true), eq (Z y true) ⊤]

end FormsAsCovers.Summit.Prime.Lift
