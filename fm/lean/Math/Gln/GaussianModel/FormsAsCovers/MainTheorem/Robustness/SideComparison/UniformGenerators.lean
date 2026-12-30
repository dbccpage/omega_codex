import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.FasterModelRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.RankConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.PolytopeSections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology RamanujanBound
open Whole (levels)
open QuaternionForms (Rk)
open Compare (IsSuited)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume

theorem exists_mesh {a b : ℚ} (le : a ≤ b) {θ : ℝ} (pos : 0 < θ) : ∃ S : Finset ℚ, (∀ t ∈ S, (t : ℝ) ∈ Icc (a : ℝ) b) ∧
    ∀ t ∈ Icc (a : ℝ) b, ∃ x ∈ S, ∃ y ∈ S, t ∈ Icc (x : ℝ) y ∧ y ≤ x + θ := by
  obtain ⟨e, z, small⟩ := exists_pos_rat_lt pos
  have p : (0 : ℝ) < e := mod_cast z
  refine ⟨(Finset.Iic (⌊(b - a : ℝ) / e⌋₊ + 1)).image fun j : ℕ => min (a + j * e) b,
    Finset.forall_mem_image.2 fun j _ => ⟨Rat.cast_le.2 (le_min (le_add_of_nonneg_right (by positivity)) le), Rat.cast_le.2 (min_le_right ..)⟩, fun t m => ?_⟩
  have top : ⌊(t - a) / e⌋₊ ≤ ⌊(b - a : ℝ) / e⌋₊ := by grw [m.2]
  have low := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 m.1) p.le))
  have high := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one ((t - a) / e))
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (top.trans le_self_add)), _, Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (Nat.succ_le_succ top)), ?_⟩
  push_cast; grind

theorem exists_grid {r : ℕ} (one : 1 ≤ r) {η : ℝ≥0} {ξ : ℝ} (η0 : 0 < η) (ξ0 : 0 < ξ) : ∃ δ ∈ Set.Ioc 0 η, ∀ᶠ θ in 𝓝[>] 0, ∃ (𝓠 : Finset ℚ) (a b c d e : _),
    Grid.IsSparse (n := r) ⟨𝓠.image (↑), θ, ξ, δ, η, a, b, c, d, e⟩ := by
  have large : (1 : ℚ) ≤ r := mod_cast one
  obtain ⟨𝓣, inside, cover⟩ := exists_mesh (a := 1 / 4) (b := r) (by linarith) ξ0
  have le : η / (𝓣.card + 1) ≤ η := div_le_self zero_le le_add_self
  refine ⟨_, ⟨by positivity, le⟩, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num), Ioc_mem_nhdsGT (show 0 < ξ / 10 by positivity)] with θ ⟨pos, small⟩ ⟨_, fine⟩
  obtain ⟨𝓠, mem, mesh⟩ := exists_mesh (a := 1 / 8) (b := r + 1) (by linarith) pos
  push_cast at inside cover mem mesh
  refine ⟨𝓠 ∪ 𝓣, pos, ⟨small, by linarith⟩, le, Finset.forall_mem_image.2 (Finset.forall_mem_union.2 ⟨mem, fun t m => by have := inside t m; grind⟩), fun t x y => ?_, by positivity,
    𝓣.image (↑), Finset.image_mono _ Finset.subset_union_right, ?_, Finset.forall_mem_image.2 inside, by simpa using cover⟩
  · obtain ⟨a, -, b, m, i, l⟩ := mesh t ⟨x, by linarith⟩
    exact ⟨b, Finset.mem_image_of_mem _ (Finset.mem_union_left _ m), i.2, by linarith [i.1]⟩
  exact (mul_le_mul' (le_add_right (Nat.cast_le.2 Finset.card_image_le)) le_rfl).trans (mul_div_cancel₀ _ (by positivity)).le

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d k R r : ℕ} [NeZero d] {X : Summit.Model P d}

theorem koszulHomologyLength_eq_of_isoError_eq_zero {H} {K : Type} [OpField K] (𝔸 : Axes (X.self.all.deg H) d) {M M' : GrMod _ (GenericFibreTheory.Rational.Spaces Kᵐᵒᵖ)} (h : ∃ f : M ⟶ M', ∀ a, isoError (f.app a) = 0) (a) :
    Ranks.koszulHomologyLength₃ 𝔸 M a = Ranks.koszulHomologyLength₃ 𝔸 M' a ∧ len (M.obj a) = len (M'.obj a) := by
  obtain ⟨f, e⟩ := h
  exact ⟨by simpa [e, sub_eq_zero] using Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := 𝔸) (c := a) f, by linarith [e a, isoError_eq (f.app a), rank_le_tgt (f.app a), rank_le_src (f.app a)]⟩

open CategoryTheory in
theorem Side.hasBed {pull : (P₀ → ℝ) → P → ℝ} {U} {L : Compare.Level X pull U} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {A B : Side X L.H 𝕋.base.Cᵐᵒᵖ} {a b} (p : A.N ≤ A.G) (q : B.N ≤ B.G)
    (x : A.HasFreeCover 𝕋 L.p a) (y : B.HasFreeCover 𝕋 L.p b) : Compare.HasFreeCover (a + b) (A.top B) (A.ker B) := by
  obtain ⟨Γ, M, j, f, of, free, onto, dim⟩ := x.pair y
  let u : A.G.mod A.N ⟶ (A.top B).mod (A.ker B false ⊓ A.ker B true) := Sub.hom (u := .inl _ A.V B.V) (fun _ _ => Prod.ext rfl (map_zero (B.y _)).symm)
    (fun _ _ m => ⟨m, zero_mem _⟩) fun _ _ m => ⟨⟨p _ m, zero_mem _⟩, m, zero_mem _⟩
  let v : B.G.mod B.N ⟶ (A.top B).mod (A.ker B false ⊓ A.ker B true) := Sub.hom (u := .inr _ A.V B.V) (fun _ _ => Prod.ext (map_zero (A.y _)).symm rfl)
    (fun _ _ m => ⟨zero_mem _, m⟩) fun _ _ m => ⟨⟨zero_mem _, m⟩, zero_mem _, q _ m⟩
  refine ⟨Γ, M, j, f ≫ (Values.first ≫ u + Values.second ≫ v), of, free, fun a => (Sub.cls_surjective a).forall.2 fun w =>
    (onto a (Sub.cls a ⟨_, w.2.1⟩, Sub.cls a ⟨_, w.2.2⟩)).imp fun z e => (congrArg (fun z => u.app a z.1 + v.app a z.2) e).trans ?_, dim⟩
  exact (map_add (Sub.cls (A := A.top B) (C := A.ker B false ⊓ A.ker B true) a) ..).symm.trans (congrArg _ (Subtype.ext (Prod.fst_add_snd w.1)))

theorem Side.isSuited {pull : (P₀ → ℝ) → P → ℝ} {U} {L : Compare.Level X pull U} {𝕋} {A B : Side X L.H _} {θ b ξ s δ η} (x : A.IsTame 𝕋 L.p L.D k R r θ b δ η)
    (y : B.IsTame 𝕋 L.p L.D k R r θ b δ η) (z : B.IsRegular 𝕋 L.ample r ξ s η) (small : Transport.AreSmall X.self L.D ((k + 1 : ℝ)⁻¹ • L.p)) :
    IsSuited k R r (100 * η) (b + b) s (A.top B) (A.ker B) := by
  have le : η ≤ 100 * η := le_mul_of_one_le_left' (by norm_num)
  have same := koszulHomologyLength_eq_of_isoError_eq_zero L.ample.axes (exists_snd (finite_top x.finite y.finite) y.le)
  obtain ⟨⟨J, a, b, c⟩, J', a', b', c'⟩ := And.intro x.dies y.dies
  refine ⟨hasBed x.le y.le x.bed y.bed, small, fun t m => (same _).1.trans_le ((z.regularDefectLe t m).trans le), fun j m => (same _).2.trans_le (z.len j m), pair J J', fun _ => Submodule.prod_mono (a _) (a' _),
    fun j m g i => Submodule.prod_mono (b j m g i) (b' j m g i), fun o => (Rk.prod ..).trans_le (le_trans ?_ (ENNReal.coe_le_coe.2 le))⟩
  cases o; exacts [(add_le_add (Rk.eq_zero (a _)).le c').trans_eq (zero_add _), (add_le_add c (Rk.eq_zero (a' _)).le).trans_eq (add_zero _)]

theorem settles_comp {ι κ : Type} {d₀} {X₀ : Summit.Model P₀ d₀} {pull U} {f : X₀.Hom X pull} {l : Filter ι} {m : Filter κ} {L : ι → Compare.Level X pull U} {t o a ε s}
    (h : Compare.HasNearQuotientTests f l L t o a ε) (lim : Tendsto s m l) : Compare.HasNearQuotientTests f m (fun i => L (s i)) (fun i => t (s i)) o a ε := fun _ _ _ v k => h (s := fun j => s (v j)) (lim.comp k)

theorem exists_of_all {α : Type} {β : α → Sort _} {p : ∀ a, β a → Prop} (h : ∀ f : ∀ a, β a, ∃ a, p a (f a)) : ∃ a, ∀ b, p a b := by
  by_contra! bad
  choose f bad using bad
  exact (h f).elim bad

theorem exists_slice {α β : Type} {𝒰 : Ultrafilter (α × β)} {𝒱 : Ultrafilter β} (all : ∀ ⦃p : α × β → Prop⦄, (∀ a, ∀ᶠ b in 𝒱, p (a, b)) → ∀ᶠ i in 𝒰, p i) {p : α × β → Prop}
    (h : ∀ᶠ i in 𝒰, p i) : ∃ a, ∀ᶠ b in 𝒱, p (a, b) :=
  by_contra fun k => (h.and (all (p := (¬p ·)) fun a => Ultrafilter.eventually_not.2 (not_exists.1 k a))).exists.elim fun _ => and_not_self

variable {n : ℕ} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready Ω n} (D : Whole.Data X c)

variable {D} in
theorem Budget.Tames.isFit {I : Type} {U} {L : I → Compare.Level D.slow D.footed.pull U} {z : Budget r} {s 𝕋 A} (h : z.Tames L (s := s) 𝕋 A) (N) :
    Ranks.IsFit levels (L := fun q => Values.stage (𝕋 q) (L (s q)).ample (Values.kind _ _ ∅)) N fun q => (A q).G.sp (A q).N := by
  obtain ⟨m, le⟩ := ((Finset.Icc 1 N).eventually_all.2 fun j _ => eventually_ge_atTop (z.bound j)).exists
  refine ⟨m, (Finset.eventually_all _).2 fun j i => (h.bounded j).mono fun q l => ⟨?_, nofun⟩⟩
  rw [Nat.cast_smul_eq_nsmul] at l
  exact (h.finite q).1.len_sp_obj_eq_toReal.trans_le ((ENNReal.toReal_le_coe_of_le_coe ((Rk.anti_right bot_le).trans l)).trans (le j i))

set_option maxHeartbeats 400000 in
theorem exists_letters : ∃ k : ℕ, ∀ᶠ R : ℕ in atTop, ∃ C : ℝ, ∀ N : ℕ, ∀ᶠ r : ℕ in atTop, ∀ {I : Type} {U} {L : I → Compare.Level D.slow D.footed.pull U} {l t cell} {ε : ℝ} (z : Budget r)
    (F : Frame D.footed.map L), F.B = D.exact → F.F = D.outline.shape.rest () → z.k = k → z.R = R → IsCompact cell → D.slow.IsBig U → D.HasMargin U z.κ →
    (∀ N : ℝ, ∀ᶠ i in l, U + N • D.footed.size ≤ (L i).p) → (∀ᶠ i in l, Transport.AreSmall D.slow.self (L i).D ((k + 1 : ℝ)⁻¹ • (L i).p)) →
    Compare.HasNearQuotientTests D.footed.map l L t (lag d) 1 ε → ε ∈ Icc 0 1 → 0 ≤ z.s → ε * z.s ≤ z.η → ∃ 𝓐, ∀ K : Case L l z cell 𝓐,
      (∀ᶠ q : Whole.Level in levels, ∀ j ∈ Finset.Icc 1 N, Ranks.koszulHomologyLength₃ (L (K.s q)).ample.axes ((K.A q).G.sp (K.A q).N) (j • (L (K.s q)).p) ≤ C * z.η) ∧
      ∀ ⦃σ N⦄, Reads levels (L <| K.s ·) K.𝕋 (fun q => t (K.s q)) σ → ∀ b, Ranks.IsRank levels (L := fun q => Values.stage (K.𝕋 q) (L (K.s q)).ample (Values.kind _ _ ∅)) N (σ b) →
        |σ b (fun q => (K.A q).G.sp (K.A q).N) - σ b fun q => (K.B q).G.sp (K.B q).N| ≤ C * z.η := by
  refine (exists_compares d).imp fun k h => h.mono fun R ⟨C, h⟩ => ⟨max (Compare.Alike.cost d * 100) (|C| * 301), fun N => ?_⟩
  filter_upwards [h, eventually_ge_atTop (N + Compare.beyond d (Compare.beyond d 0))] with r main long
  intro I U L l t cell ε z F exact letters ek eR compact big margin deep small settles mem s0 cheap
  subst ek eR
  refine exists_of_all fun K => ?_
  obtain ⟨𝒰, all, ⟨alike⟩⟩ := F.exists_alike exact letters compact big margin deep K
  have lim : Tendsto (fun i : _ × _ => (K i.1).s i.2) 𝒰 l := fun S m => all fun 𝓐 => Whole.eventually_levels.2 (.of_forall ((K 𝓐).deep · m))
  have suited := all (p := fun i => IsSuited z.k z.R r (100 * z.η) (z.b + z.b) z.s (((K i.1).A i.2).top ((K i.1).B i.2)) (((K i.1).A i.2).ker ((K i.1).B i.2))) fun 𝓐 => by
    filter_upwards [(K 𝓐).left.tame, (K 𝓐).right.tame, (K 𝓐).regular, (Whole.tendsto_levels (K 𝓐).deep).eventually small] with q using Side.isSuited
  replace main := main (f := D.footed.map) (𝒰 := 𝒰) (L := fun i => L ((K i.1).s i.2)) (𝕋 := fun i => (K i.1).𝕋 i.2) (V := fun i => ((K i.1).A i.2).V × ((K i.1).B i.2).V)
    (G := fun i => ((K i.1).A i.2).top ((K i.1).B i.2)) (N := fun i => ((K i.1).A i.2).ker ((K i.1).B i.2)) (η := 100 * z.η) (B := z.b + z.b) (t := fun i => t ((K i.1).s i.2))
    alike s0 zero_le_one mem.1
  replace main := main (settles_comp settles lim)
  obtain ⟨S, m, near⟩ := main suited
  obtain ⟨𝓐, good⟩ := exists_slice all ((alike.regular long (suited.mono fun _ => (·.regular))).and m)
  have fin (q) := Side.finite_top ((K 𝓐).left.finite q).1 ((K 𝓐).right.finite q).1
  have left (q) := Side.exists_fst (fin q) ((K 𝓐).left.finite q).2
  refine ⟨𝓐, good.mono fun q h j i => ?_, fun σ N reads b rank => ?_⟩
  · rw [← (koszulHomologyLength_eq_of_isoError_eq_zero _ (left q) _).1, ← Nat.cast_smul_eq_nsmul ℝ]
    refine (h.1 j ⟨one_half_lt_one.le.trans (mod_cast (Finset.mem_Icc.1 i).1), mod_cast (Finset.mem_Icc.1 i).2⟩ _ (.inr ⟨true, rfl⟩)).trans ?_
    grw [← le_max_left]; simp [mul_assoc]
  rw [← (rank_same rank (fun _ => rfl) ((K 𝓐).left.isFit N) left).2, ← (rank_same rank (fun _ => rfl) ((K 𝓐).right.isFit N) fun q => Side.exists_snd (fin q) ((K 𝓐).right.finite q).2).2]
  have ε0 := mem.1
  refine (near (v := (𝓐, ·)) (good.mono fun _ => And.right) reads b).trans ?_
  grw [← le_max_right, mul_assoc]
  exact mul_le_mul (le_abs_self C) (by push_cast; nlinarith only [cheap, mem.2, z.η.coe_nonneg]) (by positivity) (abs_nonneg C)

end FormsAsCovers.Summit.Robustness.Join
