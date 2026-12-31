import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.Gauges
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.CoordinateContinuity
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.LeafFractionsExist

noncomputable section
namespace SteinbergForms.Filling.Typical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local Theta
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka)
open Cells (apart)
open SteinbergForms.Cover.Points (IsTame)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {k K L : Lin} [Tensor k] [Tensor L] [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {G H Δ A Λ I J O : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] [TopologicalSpace Λ] {toH : Δ →* H}
  {mat : Δ →* GL (Fin n) ℚ_[ℓ]} (𝒮 : Sections σ A toH mat) (φ : G →* H) (e : Λ → ConfigurationLabel n H) (j : SitedFieldEmbedding k K) (j' : SitedFieldEmbedding k L) (X : Λ → Family L A)
  {𝒰 : Ultrafilter I} {𝒱 : Ultrafilter J} [Local.Unbounded 𝒰] [Local.Unbounded 𝒱] (V : ValuedPow 𝒰 1 K) {W : ValuedPow 𝒱 1 K} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))}

theorem ball_around {U B : Set (Shtuka Cl n)} (h : U ∈ Leaf.Potential.around B) : ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ B, ∀ z, apart y z ≤ r → z ∈ U := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n); exact Stage.Making.ball_around h

abbrev families (x : I → G × Shtuka Cl n) (l : Λ) := 𝒮.family V (fun i => φ (x i).1) (x · |>.2) (e l)

def generic : Set (I → G × Shtuka Cl n) := {x | HaveSameType j' ((V.diag one_pos).comp j) X (families 𝒮 φ e V x)}

variable {𝒮 φ e j j' X} (cφ : Continuous φ) (cont : Family.Continuous j' X) (rat : ∀ γ ∈ Γ, ∃ δ, toH δ = φ γ.1 ∧ (mat δ).1 = γ.2)
  (dense : ∀ g, ∀ z ∈ offGraphs n, ∀ r > 0, ∃ y : J → _, (∀ i, apart z (y i) ≤ r) ∧ (fun i => (g, y i)) ∈ generic 𝒮 φ e j j' X W)
include cφ cont rat dense

theorem exists_gauges (fin : ∀ {C}, IsCompact C → ((Γ : Set (G × SL(n, ℚ_[ℓ]))) ∩ C).Finite) (T : Test k Λ A) {C B} (c : IsCompact C) (b : Leaf.Bounded B) :
    ∃ 𝒜 ∈ Leaf.Potential.fine B, ∀ ε > 0, ∃ f : ℕ → _, (∀ n, Gauge Γ 𝒜 C B ε (f n) ∧ ∀ x ∈ C ×ˢ B, f n x ≤ 1 - T.count j' X + ε) ∧ ∀ x, (∀ᶠ i in 𝒰, x i ∈ C ×ˢ B) →
      (∀ n, ∀ᶠ i in 𝒰, f n (x i) ≤ 1 - T.count ((V.diag one_pos).comp j) (families 𝒮 φ e V x) + ε) ∧
      ∀ η > 0, ∀ᶠ n in atTop, ∀ᶠ i in 𝒰, 1 - T.count ((V.diag one_pos).comp j) (lower η (families 𝒮 φ e V x)) - ε / 2 ≤ f n (x i) := by
  obtain ⟨U, near, u⟩ := Leaf.Potential.around_bounded b
  have sub := Leaf.Potential.subset_of_around near; have sub' := prod_mono_right (s := C) sub
  obtain ⟨𝒜, charts, h⟩ := Factors.exists_gauges ⟨φ, cφ, fun b => (e (T.label b)).1, fun b => (e (T.label b)).2.1, fun b => Real.exp (e (T.label b)).2.2.1,
    fun _ => Real.exp_pos _⟩ 𝒮 (T.flat e) (j <| T.mark ·) fin rat c u.bounded
  refine ⟨𝒜, Leaf.Potential.fine_mono sub charts, fun ε p => ?_⟩
  obtain ⟨f, gauge, lim⟩ := h _ (half_pos p)
  replace lim {I : Type} {𝒰 : Ultrafilter I} [Local.Unbounded 𝒰] (V : ValuedPow 𝒰 1 K) {x : I → _} (h : ∀ᶠ i in 𝒰, x i ∈ C ×ˢ U) :=
    lim (X := 𝒮.flats V (fun i => φ (x i).1) (x · |>.2) T e) h fun _ => IsTame.converges ⟨_, u.bounded.tame, h.mono fun _ => And.right⟩ _ _ (Real.exp_pos _)
  have top {I : Type} {𝒰 : Ultrafilter I} [Local.Unbounded 𝒰] (V : ValuedPow 𝒰 1 K) {x : I → _} (h : ∀ᶠ i in 𝒰, x i ∈ C ×ˢ U) (n) :
      ∀ᶠ i in 𝒰, f n (x i) ≤ 1 - T.count ((V.diag one_pos).comp j) (families 𝒮 φ e V x) + ε / 2 := by rw [← 𝒮.count_flat]; exact (lim V h).1 n
  refine ⟨f, fun n => ?_, fun x h => ?_⟩
  · obtain ⟨N, o, r, q, l⟩ := (gauge n).near
    refine ⟨⟨(gauge n).mem, (gauge n).inv, ⟨N, o, r, q, fun x i y k a b => by linarith [l x (sub' i) y (sub' k) a b]⟩, fun V a l g i z k =>
      ((gauge n).touched V a (l.trans sub) g i z k).imp fun _ h => ⟨h.1, h.2.1.trans (by linarith), h.2.2⟩⟩, fun x i => ?_⟩
    obtain ⟨s, ball, s0, sr⟩ := ((ball_around near).and (Ioc_mem_nhdsGT q)).exists
    obtain ⟨y, close, good⟩ := dense x.1 x.2 (b.log_ne i.2) s s0
    have mem (a) : (x.1, y a) ∈ C ×ˢ U := ⟨i.1, ball _ i.2 _ (close a)⟩
    obtain ⟨a, h⟩ := (top W (.of_forall mem) n).exists
    linarith [l x (sub' i) _ (mem a) (by simpa using mem_of_mem_nhds o) ((close a).trans sr), good T]
  replace h := h.mono fun _ i => sub' i
  refine ⟨fun n => (top V h n).mono fun _ _ => by linarith, fun η q => ?_⟩
  obtain ⟨z, t, eq⟩ := IsTame.exists_eq (𝒱 := 𝒰) (z := (x · |>.2)) ⟨_, u.bounded.tame, h.mono fun _ => And.right⟩
  obtain ⟨τ, o, l⟩ := 𝒮.count_flat_le V (fun i => φ (x i).1) t T e ((V.diag one_pos).comp j) q
  unfold Sections.flats at l; simp only [← SteinbergForms.Cover.Points.family_congr eq, ← SteinbergForms.Cover.Points.limit_congr eq] at l
  exact ((lim V h).2 τ o).mono fun _ h => h.mono fun _ h => (sub_le_sub_right (sub_le_sub_left l 1) _).trans h

variable {V} in
theorem ae_generic {out : I → O} {y} {Y : Filled Γ V out y} (h : Y.Typical) (ce : Continuous e) {𝒯 : Set (Test k Λ A)} (count : 𝒯.Countable) (tests : Test.Dense 𝒯)
    (anchor : Anchored 𝒰 Y.disc (generic 𝒮 φ e j j' X V)) (b) (r : Fin 2 → Fin n → ℚ) :
    ∀ᶠ x in (Y.toric.vertex b (r · ·)).mean.ae, IsTame 𝒰 (Y.pt x · |>.2) ∧ Y.pt x ∈ generic 𝒮 φ e j j' X V := by
  have := count.to_subtype
  have gauges := fun T {C B} => exists_gauges V cφ cont rat dense h.finite T (C := C) (B := B)
  obtain ⟨C, B, c, d, mem⟩ := h.bounded b (r · ·)
  refine (mem.and (h.le (α := 𝒯) (R := fun T x => 1 - T.1.count ((V.diag one_pos).comp j) (families 𝒮 φ e V x)) (ρ := fun T => 1 - T.1.count j' X)
    (fun T C B c d => ?_) anchor b r)).mono fun x ⟨mem, le⟩ => ?_
  · refine (gauges T c d).imp fun _ => .imp_right fun h ε p => (h ε p).imp fun f => .imp_right fun h x i => ⟨(h x i).1, fun good => ?_⟩
    obtain ⟨η, l, q⟩ := ((((cont.tendsto T).eventually_le_const (lt_add_of_pos_right _ (half_pos p))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
    have := good (T.1.vary (T.1.param η)); simp only [Test.count_param] at this
    exact ((h x i).2 η q).mono fun _ h => h.mono fun _ _ => by linarith
  have tame : IsTame 𝒰 (Y.pt x · |>.2) := ⟨B, d.tame, mem.mono fun _ => And.right⟩
  obtain ⟨z, t, eq⟩ := tame.exists_eq
  refine ⟨tame, tests.haveSameType_of_count_le (by unfold families; rw [SteinbergForms.Cover.Points.family_congr eq]; exact 𝒮.semi_family V _ t ce) cont
    (fun T _ η q => le_of_forall_pos_le_add fun ε p => ?_) fun T i => (sub_le_sub_iff_left 1).1 (le ⟨T, i⟩)⟩
  obtain ⟨f, top, lim⟩ := (gauges T c d).choose_spec.2 _ (half_pos p)
  obtain ⟨n, l⟩ := ((lim _ mem).2 η q).exists
  obtain ⟨i, l, k⟩ := (l.and mem).exists
  linarith [(top n).2 _ k]

end SteinbergForms.Filling.Typical
