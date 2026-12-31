import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.ExtensionToCovers
import Gln.GaussianModel.SteinbergForms.Sheets.Defs

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree
open SteinbergRankThree.Constants (Enlargement)
variable {L k E : Lin} [World L] [GaussianFoundations.Integers.Large L] [Tensor k] [Complete k] [IsRich k] [Tensor E] [Complete E] {Z Z' : GaussianFoundations.Flow}
  {Θ : GaussianFoundations.Integers.Theta L} {N : GaussianFoundations.Integers.Cover Θ Z} {N' : GaussianFoundations.Integers.Cover Θ Z'} {I : Type} {𝒰 : Ultrafilter I} {M : I → ℝ}
  {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)]

omit [GaussianFoundations.Integers.Large L] [IsRich k] [Complete E] in
theorem IsDiagonal.comp {k' E' Ω : Lin} [Tensor k'] [Complete k'] [Tensor E'] [Tensor Ω] [ValuedField Ω] {𝓔 : Enlargement N k E} {𝓔' : Enlargement N' k' E'}
    {ξ : PartialFieldEmb N.field k} {ξ'} {x : SitedFieldEmbedding E' Ω} (h : IsDiagonal 𝓔' ξ' x) {i : SitedFieldEmbedding E E'} {j : SitedFieldEmbedding k k'} (c : i.comp 𝓔.const = 𝓔'.const.comp j)
    (a : ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, N.field A → ∃ B, N'.field B ∧ i (𝓔.old A) = 𝓔'.old B ∧ j (ξ A) = ξ' B) : IsDiagonal 𝓔 ξ (x.comp i) := by
  replace c {ι : Type} [Finite ι] (Y : k.Sub ι) : i (𝓔.const Y) = 𝓔'.const (j Y) := congr($c Y)
  refine ⟨fun θ p _ _ _ _ f Y => by simpa only [SitedFieldEmbedding.comp_apply, c, ← Hom.map_map, Emb.rk_eq] using h.1 p f (j Y), fun m => ?_⟩
  obtain ⟨B, b, s, t⟩ := a m
  simpa [c, s, t] using h.2 b

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ} {e : Maass.PPoint N.field K} {φ : Z}
  (s : Sheet N e φ 𝒦) {j : SitedFieldEmbedding k K}

namespace Sheet

theorem exists_emb (pos : 0 < Z.pos φ) {𝓔 : Enlargement N k E} {ξ : PartialFieldEmb N.field k} (point : 𝓔.Over ξ)
    (first : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → e A = j (ξ A)) {P : Power K 𝒦} (F : Fibre P) :
    ∃ x : SitedFieldEmbedding E P.V.K, x.comp 𝓔.const = P.diag.comp j ∧ ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → x (𝓔.old A) = s.leg F A :=
  𝓔.exists_emb fun _ _ A a Y => by
    have far : Tendsto (fun n : ℕ => φ ^ n) atTop (cocompact Z) := (tendsto_comap_iff.2 (Tendsto.mono_right
      (by simpa [Function.comp_def] using tendsto_natCast_atTop_atTop.atTop_mul_const pos) atTop_le_cocompact)).mono_right (comap_cocompact_le Z.continuous_pos)
    rw [inf_comm]
    exact tendsto_nhds_unique (s.type F (j Y) a) (((point.tendsto a Y).comp far).congr fun n => by
      rw [first (N.act.mem _ a), inf_comm, ← Hom.map_inf, Emb.rk_eq]; rfl)

theorem exists_emb_larger (pos : 0 < Z.pos φ) {f} (r : Maass.Legs.Restricts N' N f) {𝓔 : Enlargement N' k E} {ξ : PartialFieldEmb N'.field k} (point : 𝓔.Over ξ)
    (first : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → e A = j (ξ A)) {P : Power K 𝒦} (F : Fibre P) {Ω : Lin} [Tensor Ω] [Complete Ω]
    {τ : SitedFieldEmbedding P.V.K Ω} {y : PartialFieldEmb N'.field Ω} (second : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → y A = τ (s.leg F A)) :
    ∃ x : SitedFieldEmbedding E Ω, x.comp 𝓔.const = τ.comp (P.diag.comp j) ∧ ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N'.field A → x (𝓔.old A) = y A := by
  obtain ⟨_, _, _, 𝓕, base⟩ := Constants.exists_enlargement N 𝓔.base
  obtain ⟨x, c, o⟩ := s.exists_emb pos (𝓔 := 𝓕) (ξ := ξ.restrict r.le) (fun _ _ _ n => base ▸ point n) first F
  obtain ⟨i, c', -, o'⟩ := 𝓕.exists_hom 𝓔 r (.id k) (by simp [base])
  refine exists_emb_of_theta 𝓔 y.toPPoint _ (fun _ _ X Y a b =>
    ((y.rk_eq (N'.le (Θ.field.sup a b))).symm.trans (congrArg rk (y.map_sup (N'.le a) (N'.le b)))).le) fun _ _ A a Y => ?_
  have := ((τ.comp x).rk_eq (𝓕.old A ⊓ 𝓕.const Y)).trans (i.rk_eq _).symm
  rwa [Hom.map_inf, Hom.map_inf, o' _ _ (N.le a), ← i.comp_apply, c', τ.comp_apply, τ.comp_apply, ← x.comp_apply 𝓕.const, c, o _ _ (N.le a), ← second (N.le a)] at this

variable {P : I → Power K 𝒦} {F : ∀ i, Fibre (P i)} (big : Tendsto M 𝒰 atTop) (circle : ∀ᶠ i in 𝒰, (F i).OnCircle (M i))
include big circle

theorem exists_diagonal_larger {f} (r : Maass.Legs.Restricts N' N f) (𝓔 : Enlargement N' k E) {ξ : PartialFieldEmb N'.field k}
    (first : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → e A = j (ξ A)) {τ : ∀ i, SitedFieldEmbedding (P i).V.K (Ω i)} (valued : ∀ i, IsScalingEmbedding (τ i) 1)
    {x : ∀ i, SitedFieldEmbedding E (Ω i)} (const : ∀ i, (x i).comp 𝓔.const = (τ i).comp ((P i).diag.comp j))
    (second : ∀ i (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → x i (𝓔.old A) = τ i (s.leg (F i) A)) (V : ValuedProd 𝒰 Ω M) :
    ∃ (g : Z') (y : SitedFieldEmbedding E V.K), f g = 1 ∧ IsDiagonal 𝓔 ξ y ∧ ∀ {ι : Type} [Finite ι] (X : E.Sub ι), y X = V.lim fun i => x i (𝓔.act g X) := by
  have pos := big.eventually_gt_atTop 0
  replace const i {ι : Type} [Finite ι] (Y : k.Sub ι) : x i (𝓔.const Y) = τ i ((P i).diag (j Y)) := congr($(const i) Y)
  have u {θ : ℝ} (p : 0 < θ) {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) Y : test θ f (V.lim fun i => x i (𝓔.const Y)) = rk (Y.map f) := by
    rw [← j.rk_eq, Hom.map_map]
    exact V.test_lim_eq (((tendsto_test_atTop f (j Y)).comp (big.const_mul_atTop p)).congr' (pos.mono fun i z => by
      simpa [const] using ((((P i).V.isScalingEmbedding₂ one_pos).comp (valued i)).test_eq f (j Y) (mul_pos p z)).symm))
  obtain ⟨y, lim⟩ : ∃ y : SitedFieldEmbedding E V.K, ∀ {ι : Type} [Finite ι] (X : E.Sub ι), y X = V.lim fun i => x i X :=
    exists_emb_of_point 𝓔 (V.point.comp (.ulim 𝒰 fun i => (x i).toPoint)) (fun _ _ _ _ f Y => (u one_pos f Y).ge.trans (test_le_rk_map ..))
      fun _ _ A Y a => (V.le_excess_lim_iff (X := fun i => x i (𝓔.old A)) (Y := fun i => x i (𝓔.const Y))).2 fun ε z => by
        obtain ⟨C, p, h⟩ := s.order (j Y) (N.le a) ε z
        refine ⟨C, p, ?_⟩
        filter_upwards [pos, circle, big.eventually h] with i q c h
        change _ ≤ (Tests.of _).exc (C * M i) _ _ + _
        rw [Tests.excess_of_ultrapower .., ← (x i).excess_hom_eq, const, second i _ _ (N.le a), Emb.excess_hom_eq, (valued i).excMod_eq .., mul_one]
        exact h _ _ c
  obtain ⟨g, z, d⟩ := exists_isDiagonal 𝓔 r ξ (x := y) (fun θ p _ _ _ _ f Y => by simpa [lim] using u p f Y) fun _ _ A a => by
    rw [lim, lim, V.red_lim_eq_iff]
    refine fun ε z => (s.near a ε z).imp fun c ⟨p, h⟩ => ⟨p, ?_⟩
    filter_upwards [pos, circle, big.eventually h] with i q o h
    change (Tests.of _).dist (c * M i) _ _ ≤ _
    rw [Tests.dist_of .., const, second i _ _ a, (valued i).distMod_eq .., mul_one, ← first a]
    exact h _ _ o
  exact ⟨g, _, z, d, fun _ => lim _⟩

theorem exists_diagonal (𝓔 : Enlargement N k E) {ξ : PartialFieldEmb N.field k} (first : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → e A = j (ξ A))
    {x : ∀ i, SitedFieldEmbedding E (P i).V.K} (const : ∀ i, (x i).comp 𝓔.const = (P i).diag.comp j)
    (second : ∀ i (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → x i (𝓔.old A) = s.leg (F i) A) (V : ValuedProd 𝒰 (fun i => (P i).V.K) M) :
    ∃ y : SitedFieldEmbedding E V.K, IsDiagonal 𝓔 ξ y ∧ ∀ {ι : Type} [Finite ι] (X : E.Sub ι), y X = V.lim fun i => x i X := by
  obtain ⟨g, y, (rfl : g = 1), d, e⟩ := s.exists_diagonal_larger big circle (f := .id Z) ⟨le_rfl, Function.surjective_id, fun _ => rfl, fun _ _ _ => rfl⟩ 𝓔 first
    (fun _ => .id) const second V
  exact ⟨y, d, by simpa [𝓔.act.one_apply] using @e⟩

end Sheet
end SteinbergForms.Sheets
