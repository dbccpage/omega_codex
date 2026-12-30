import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.SharpSchwarz.LeafSchwarz
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.ProductReadings

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {T Q : Set Site} {P : CellParameters G} {S : Shape} {D : Discs S}
  {B B₁ U Y : Set (Pt (m + 1))} {𝒞 : Set (Set (Pt (m + 1)))} {F : Set Γ} {A : Leaf.Annulus} {Ψ : Pt (m + 1) → ℝ≥0} {μ θ a b t : ℝ} {g : Equiv.Perm Site}
  {z : Pt (m + 1)} {Z : Set G}

variable (P B B₁ 𝒞) in
structure Covers : Prop where
  finite : 𝒞.Finite
  cover : B₁ ⊆ ⋃₀ 𝒞
  affinoid : ∀ V ∈ 𝒞, Affinoid V ∧ V ⊆ B
  tight : ∀ V ∈ 𝒞, ∀ z ∈ V, ∀ w, apart z w ≤ P.radius → w ∈ V

theorem Covers.subset (h : Covers P B B₁ 𝒞) : B₁ ⊆ B := h.cover.trans (sUnion_subset (h.affinoid · · |>.2))

theorem Fixed.above (h : Fixed B) (b : Leaf.Bounded B) (A) : Fixed (above A B) := by
  obtain ⟨V, a, l⟩ := b.exists_affinoid
  convert h.inter (affinoid_above a A).fixes using 1
  exact Set.ext fun _ => ⟨fun m => ⟨m.1, l m.1, m.2⟩, fun m => ⟨m.1, m.2.2⟩⟩

theorem Work.Port.ball {L' T' s} {Φ : Pair L L' T T'} {R : Rows Z s Φ} {h : Work P D B 𝒞 A Ψ μ θ R} (o : h.Port z) : (h.patch o.V).piece z ⊆ P.ball z S.wide :=
  ((h.patch _).between _ o.chart.mem).subset.trans (h.fits.tube_subset o.mem.1 _ le_rfl)

theorem Covers.eventually_patch (h : Covers P B B₁ 𝒞) (k : ∀ V ∈ 𝒞, ∃ U ⊇ V, ∀ᶠ a in atTop, Nonempty (Cuts U a)) (l : 10 * P.loss ≤ P.depth) :
    ∀ᶠ S in thin, ∀ (D : Discs S) A A', IsCentre (m := m) S A A' (·.base) → ∀ᶠ k in atTop, ∀ V : 𝒞, Nonempty (Patch k P D (above A V.1) (above A' V.1)) := by
  have := h.finite.to_subtype
  suffices ∀ V : 𝒞, ∀ᶠ S in thin, ∀ (D : Discs S) A A', IsCentre (m := m) S A A' (·.base) → ∀ᶠ k in atTop, Nonempty (Patch k P D (above A V.1) (above A' V.1)) from
    (eventually_all.2 this).mono fun _ k D A A' c => eventually_all.2 (k · D A A' c)
  intro ⟨V, i⟩
  obtain ⟨⟨U, s, k⟩, v, -⟩ := And.intro (k V i) (h.affinoid V i)
  rw [thin_iff]; filter_upwards [k, shell_small v.bounded.tame P.radius_pos] with a ⟨c⟩ small
  exact (c.eventually_patch l).mono fun _ k => k.mono fun _ k D A A' ce => k _ rfl D _ _ (affinoid_above v _) (affinoid_above v _) (fun _ m => s m.1)
    fun z m t r l w j => ⟨h.tight V i z m.1 w (small z m.1 _ w j.1), ce.mem m.2 (j.2.trans l)⟩

namespace Twin
variable (Φ : Twin L L P D T B A (·.base) Ψ μ θ) (sw : Stage.Swap T Q g) (c : Covers P B B₁ 𝒞) (o : D.outer = S.wide) (wd : S.wide ≤ P.radius)
  (pos : ∀ z ∈ above A B, 0 < Ψ z)

include pos in
theorem le_depth (i : z ∈ above A B) : P.depth + 2 - lg (Ψ z) ≤ Φ.θ - Φ.C := by have := Φ.deep z i; rw [← pw_neg_lg_of_pos (pos z i), ← pw_add, negPower_le_negPower] at this; linarith

include c

theorem exists_ball (i : z ∈ above A B₁) : ∃ V ⊆ above Φ.A' B, Affinoid V ∧ P.ball z S.wide ⊆ V := let ⟨V, a, b⟩ := c.cover i.1
  ⟨_, above_mono (c.affinoid V a).2, affinoid_above (c.affinoid V a).1 _, fun w k => ⟨c.tight V a z b w k.1, Φ.centre.mem i.2 k.2⟩⟩

include o wd pos

theorem tamed {q : L.Fun →ₗ[_] Bop K} (p : IsBoundedFunctional T Z U q) (i : z ∈ above A B₁) (self : z ∈ U) (l : ∀ w ∈ U, w ∈ above A B ∧ w ∈ S.ball z D.inner ∧ Ψ w ≤ pw t) :
    let χ := ∑ k, op (g • (q (Φ.fst k) * Φ.coef k)) • Φ.snd k
    χ.IsSection (above Φ.A' B) (Φ.θ - Φ.C) ∧ Tamed P D z t χ := by
  intro χ
  obtain ⟨V, v, aff, s⟩ := Φ.exists_ball c i
  have sec : χ.IsSection _ _ := Φ.right.sum fun k => ((p.deep (Φ.left.low (l · · |>.1) k)).mul (Φ.deep_coef k)).perm g
  have : Low χ univ (P.ball z S.wide) t := .sum fun k _ => ((Φ.right.le k).smul _).mono (subset_univ _) (s.trans v) fun w j => by
    obtain e | e := eq_zero_or_pos (Φ.w' k w); · simp [e]
    have E := pw_neg_lg_of_pos (div_pos (negPower_pos t) e)
    refine (le_div_iff₀ e).1 ((deep_iff_power.1 (((p.deep ((Φ.left.le k).mono (subset_univ _) (l · · |>.1) fun u a => le_of_le_of_eq ?_ E.symm)).mul
      (Φ.deep_coef k)).perm g)).trans_eq E)
    obtain ⟨a, b, l⟩ := l u a
    exact (le_div_iff₀ e).2 (((Φ.le k 1 u a w (v (s j)) (by simpa using apart_le_of ((apart_rev b.1).trans wd) j.1)).2
      (by simpa [o] using Local.sub_le j.2 (b.2.trans D.inner_lt.le))).1.trans l)
  exact ⟨sec, (sec.near V v aff).mono s fun _ _ => (Φ.deep z (l z self).1).trans (by grw [(l z self).2.2, ← pw_add]; exact negPower_anti (by linarith)), o ▸ this,
    this.of_le .rfl .rfl (sub_le_self _ D.rise_nonneg)⟩

theorem splits {v : Leaf.Vertex m} {V} {X : L.Listing v V} {d e π} (R : X.Jets d T e π) (f : Scene.IsFine (Φ.pair sw) S B₁ F A (·.base) Ψ D.inner X d e)
    (fits : Fits P S B₁ (L.toSL '' F)) (one : 1 ∈ F) {η j T' ρ} (i : η ∈ F) (win : (X.point j).1 • P.leaves.supp ⊆ L.window)
    (lv : Z ⊆ L.toG η • (X.point j).1 • P.leaves.supp) (cell : Cell L P D T' ρ (X.point j))
    (h : ‖∑ k, g • cell.read (Φ.snd k) * ((R j).read (Φ.fst k) * Φ.coef k)‖₊ ≤ pw θ * Ψ (X.point j).2) : Work.Splits (Φ.pair sw) P D B₁ Ψ Z θ R η j := fun z b near => by
  obtain ⟨self, _, _⟩ := And.intro (f.subset j (X.point_mem j).2) (And.intro P.loss_pos P.loss_le)
  have E := pw_neg_lg_of_pos (pos _ (above_mono c.subset self))
  obtain ⟨sec, tame⟩ := Φ.tamed (g := g) (U := X.piece j) (Z := X.leaves j) (t := -lg (Ψ (X.point j).2)) c o wd pos
    ⟨(R j).on_read .rfl, fun k => deep_iff_power.2 ((R j).le (k.of_le .rfl (sep_subset ..) le_rfl))⟩ self (X.point_mem j).2 fun w k =>
      ⟨above_mono c.subset (f.subset j k), ⟨by simpa using ((f.near j w k).2 1 one).2, (norm_sub_rev ..).trans_le (f.near j w k).1⟩,
        by simpa [E] using ((f.near j w k).2 1 one).1.le⟩
  have sub {z t} (i : z ∈ above A B₁) : S.tube z t D.inner ⊆ above Φ.A' B :=
    let ⟨_, a, _, b⟩ := Φ.exists_ball c i; (fits.tube_subset i.1 _ D.inner_lt.le).trans (b.trans a)
  rw [slice_eq]; generalize eq : ∑ k, op (g • ((R j).read (Φ.fst k) * Φ.coef k)) • Φ.snd k = χ at sec tame
  refine ⟨(L.transport g 1 1).map (L.act η (op (cell.read χ) • cell.lift)),
    by simpa using (L.transport g 1 1).analytic_iff.2 (((cell.analytic univ).smul (cell.read χ)).act η), (transport_le _).2 ?_, ?_⟩
  · rw [← E, ← pw_add, ← deep_iff_power] at h
    refine Low.of_le ((cell.low_lift.mul_deep ((h.perm g).of_eq (by simp [← eq, Finset.smul_sum, sw.copy_copy, -op_mul]))).act η) (by simp)
      ((fits.tube_anti (by linarith)).trans ((fits.tube_move ⟨η, i, rfl⟩ b near ⟨le_rfl, P.depth_pos.le⟩ D.inner_lt.le).trans (smul_set_mono (fits.tube_subset self.1 _ o.ge))))
  have T := sub_add_cancel P.depth P.loss ▸ fits.tube_move (t := P.depth - P.loss) ⟨η, i, rfl⟩ b near ⟨by linarith, by linarith⟩ le_rfl
  obtain ⟨V, v, -, s⟩ := Φ.exists_ball c self
  rw [← map_sub, Low, transport_le]
  convert (Low.of_le (t := P.depth - 5 * P.loss - lg (Ψ (X.point j).2)) ((cell.low_sub fits self.1 tame).act η) lv T).sub
    (Low.of_le (sec.invariant η) (lv.trans (smul_set_mono win)) (subset_inter (fun w k => ?_) (T.trans (smul_set_mono (sub self))))
      (by linarith [Φ.le_depth pos (above_mono c.subset self)])) using 1
  · rw [map_sub]; abel
  obtain ⟨⟨V, x, y⟩, u, a, rfl⟩ := And.intro (c.cover b) (T k)
  exact ⟨(c.affinoid V x).2 (c.tight V x z y _ (fits.small z b _ _ k.1)), by simpa using (sub self a).2⟩

theorem eventually_work (b : Leaf.Bounded B) (fx : Fixed B) (fits : Fits P S B₁ {1}) (small : 100 * P.loss ≤ 1) (p : θ ∈ Icc 0 P.depth) (n : MeasurableSet Z) :
    ∀ᶠ s : Leaf.Stage in atTop, ∀ patch : ∀ V : 𝒞, Patch s.2 P D (above A V.1) (above Φ.A' V.1), ∃ (R : Rows Z s (Φ.pair sw)) (h : Work P D B₁ 𝒞 A Ψ μ θ R),
      ∀ V, ∀ z ∈ B₁, (patch V).At z → Nonempty (h.Port z) := by
  obtain ⟨_, δ⟩ := And.intro c.finite.to_subtype (div_pos P.loss_pos (show 0 < 6 by simp))
  have aff (A) (V : 𝒞) := And.intro (affinoid_above (c.affinoid V V.2).1 A) (above_mono (A := A) (c.affinoid V V.2).2)
  filter_upwards [Φ.left.eventually_mem (b.subset (sep_subset ..)) (fx.above b _) Φ.nonneg δ (aff _), L.eventually_level, (L.translate g 1 1).eventually_level,
    (Φ.weighted sw).eventually_mem (b.subset (sep_subset ..)) (fx.above b _) Φ.nonneg δ (aff _), eventually_all.2 fun V => (aff Φ.A' V).1.fixes] with s x l l' y f patch
  obtain ⟨R, H⟩ := exists_rows₂ (Φ := Φ.pair sw) Z x y l Φ.deep_coef
  refine ⟨R, ⟨_, _, _, _, _, _, _, Φ.left, Φ.weighted sw, Φ.deep_coef, l', n, fits, wd, ⟨small, p.1⟩, above_mono c.subset, fun _ i => Φ.le_depth pos (above_mono c.subset i),
    fun _ => ?_, c.finite, c.cover, c.tight, fun V => ⟨(aff _ V).1, (aff _ V).2, f V⟩, patch, fun V => ⟨-Φ.C - P.loss / 6, -Φ.C - P.loss / 6, _, Φ.nonneg, by linarith,
      H.mono fun _ H k => ⟨fun u => ((H k).1 u).1 V, fun u => ((H k).2 u).1 V⟩⟩⟩, fun V z i h => ⟨V, ⟨i, h.mem.2⟩, h, (Split.nonempty_taylorTests ..).some⟩⟩
  filter_upwards [R.tendsto.eventually H, R.integral] with v H int z i e eq w j
  obtain ⟨V, a, -, s⟩ := Φ.exists_ball c i
  replace i := above_mono c.subset i
  have le (k) : max (Φ.w k z) (pw Φ.θ) * max (Φ.w' k w) (pw Φ.θ) ≤ pw (e + -lg (Ψ z)) := by
    have l : e + -lg (Ψ z) ≤ Φ.θ - Φ.C := by obtain rfl | ⟨rfl, -⟩ := eq <;> linarith [Φ.le_depth pos i, p.1, p.2]
    have := (Φ.le k 1 z i w (a (s j)) (by simpa using j.1)).2 (o ▸ j.2)
    simp only [NNReal.mul_sup, NNReal.sup_mul, max_le_iff]
    refine ⟨⟨by rw [pw_add, pw_neg_lg_of_pos (pos z i)]; obtain rfl | ⟨rfl, e⟩ := eq; exacts [by simpa using this.1, this.2 e], ?_⟩, ?_, ?_⟩ <;>
      [grw [Φ.right.bdd k w (a (s j))]; grw [Φ.left.bdd k z i]; skip] <;> rw [← pw_add] <;> exact negPower_anti (by linarith [Φ.nonneg])
  refine Local.sum_le (p_rpow_pos _).le fun y _ => ?_
  grw [mul_assoc, norm_mul, int, one_mul, ← power_coe, ← coe_nnnorm, NNReal.coe_le_coe, nnnorm_mul, ((H _).1 _).2 z i, ((H _).2 _).2 w (a (s j)), ← mul_pow, mul_mul_mul_comm, le,
    ← pw_add, ← pw_add, negPower_pow]
  exact le_of_eq (by ring_nf)

theorem exists_work (b : Leaf.Bounded B) (fx : Fixed B) (fits : Fits P S B₁ {1}) (small : 100 * P.loss ≤ 1) (p : θ ∈ Icc 0 P.depth) (n : MeasurableSet Z)
    (patch : ∀ᶠ k in atTop, ∀ V : 𝒞, Nonempty (Patch k P D (above A V.1) (above Φ.A' V.1))) {q : Leaf.Stage → Prop} (e : ∀ᶠ s in atTop, q s) (f : U.Finite) :
    ∃ (s : _) (R : Rows Z s (Φ.pair sw)) (h : Work P D B₁ 𝒞 A Ψ μ θ R), q s ∧ ∀ z ∈ U, z ∈ above A B₁ → Nonempty (h.Port z) := by
  obtain ⟨_, s, H⟩ := And.intro c.finite.to_subtype (eventually_atTop.1 (e.and (Φ.eventually_work sw c o wd pos b fx fits small p n)))
  obtain ⟨k, patch, l⟩ := (patch.and (eventually_ge_atTop s.2)).exists
  obtain ⟨𝕜, a, u⟩ := ((f.eventually_all.2 fun z _ => eventually_all.2 fun V => eventually_imp_distrib_left.2 ((patch V).some.eventually_at (z₀ := z))).and
    (eventually_ge_atTop s.1)).exists
  obtain ⟨e, H⟩ := H (𝕜, k) ⟨u, l⟩
  obtain ⟨R, h, H⟩ := H (patch · |>.some)
  exact ⟨_, R, h, e, fun z i j => let ⟨V, x, y⟩ := c.cover j.1; H ⟨V, x⟩ z j.1 (a z i _ ⟨y, j.2⟩)⟩

theorem low_core {s} {x : G × Pt (m + 1)} {R : Rows (x.1 • P.leaves.core) s (Φ.pair sw)} {h : Work P D B₁ 𝒞 A Ψ μ θ R} (k : h.Holds Z (above A Y) b a) (port : h.Port x.2)
    (n : MeasurableSet Z) (big : (1 - P.err) * P.depth + θ ≤ b) (lb : b + θ + 1 ≤ P.depth) (la : a ≤ θ) (sub : S.ball x.2 D.inner ⊆ Y)
    (l : ∀ z ∈ above A (S.ball x.2 D.inner), Ψ z ≤ pw t) {T' ρ} (cell : Cell L P D T' ρ x) (sites : T' ⊆ T) :
    Low (∑ k, op (g • (cell.core * cell.read (Φ.snd k)) * Φ.coef k) • Φ.fst k) Z (above A (S.ball x.2 D.inner)) (t + a - 23 * P.loss) := by
  obtain ⟨⟨V, v, i⟩, _, _, _, _⟩ := And.intro (c.cover port.mem.1) (And.intro P.loss_pos (And.intro (mul_pos (sub_pos.2 P.err_mem.2) P.depth_pos) h.small))
  have ball : S.ball x.2 D.inner ⊆ V := fun w m => c.tight V v _ i w (m.1.trans wd)
  have top := above_mono (A := A) (ball.trans (c.affinoid V v).2)
  have self : x.2 ∈ above A (S.ball x.2 D.inner) := ⟨by simp [Shape.ball, D.wide_pos.le, D.inner_pos.le], port.mem.2⟩
  have le (z m) := negPower_le_negPower.1 ((pw_neg_lg_of_pos (pos z (top m))).trans_le (l z m))
  obtain ⟨_, _⟩ := And.intro (le _ self) (h.deep _ port.mem)
  refine ((fixed_ball _ (c.affinoid V v).1 ball D.wide_pos D.inner_pos).above ((c.affinoid V v).1.bounded.subset ball) A).low n Φ.left.sites fun q p => ?_
  obtain ⟨-, tame⟩ := Φ.tamed (g := g) c o wd pos p port.mem self fun w m => ⟨top m, m.1, l w m⟩
  let E := L.transport g 1 1
  obtain ⟨χ, an, x₁, x₂⟩ := port.taylorTests.exists_split (φ := (Φ.pair sw).swap.slice q) (b := (1 - P.err) * P.depth) (b₁ := b) (t := t + a - 11 * P.loss)
    (t₀ := t + a - 11 * P.loss - θ) h.level h.measurable ((h.patch _).between _ port.chart.mem) (by linarith) (by linarith) (by linarith) (by linarith)
    (let ⟨χ, a, (e : Low ..)⟩ := tame.near; ⟨E.map χ, .subset (by simpa using E.analytic_iff.2 a) port.ball, by
      rw [slice_eq, ← map_sub, transport_le]; exact e.of_le .rfl port.ball⟩)
    (by rw [slice_eq, Low, transport_le]; exact Low.of_le tame.outer (subset_univ _) (o ▸ port.ball)) fun π low =>
      (p.deep (k.low (t := t + a) port n (by linarith) lb (by linarith) (fun z m => ⟨m.imp_left (sub ·), m, by linarith [le z m]⟩) low)).of_eq
        (Pair.slice_swap _ (p.on <| Φ.left.on ·) ((port.taylorTests.isBoundedFunctional_read h.level h.measurable (Φ.pair sw).right.1).on <| h.right.on ·)).symm
  obtain ⟨χ, rfl⟩ := E.map.surjective χ
  rw [slice_eq, ← map_sub, Low, transport_le] at x₂
  refine (((cell.proj_core.deep.mul (cell.deep (Low.of_le ((transport_le E).1 x₁) (subset_univ _) (o ▸ .rfl) le_rfl))).add
    (cell.deep_core_near h.fits port.mem.1 ((tame.near.mono .rfl fun _ _ => negPower_anti (by linarith)).sub
      (E.analytic_iff.1 (an.subset (subset_univ _))).near) x₂).mono).perm g).of_eq ?_
  rw [← mul_add, ← map_add, add_sub_cancel]
  simp only [map_sum, map_smul, op_smul_eq_mul, Finset.mul_sum, Finset.smul_sum]; refine Fintype.sum_congr _ _ fun k => ?_
  rw [← mul_assoc, smul_mul' g _ (g • _), sw.copy_copy]
  exact (((p.on (Φ.left.on k)).commute (((cell.on_core.mono sites).mul (cell.on_read sites (Φ.right.on k))).perm g) (Φ.pair sw).disjoint).left_comm _).symm

end Twin
end SteinbergForms.Filling.Cells
