import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.Defs
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.EnlargementRanks
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points.LimitAtInfinity
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers.ThetaCodeGaloisExtension

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass SteinbergRankThree SteinbergRankThree.Constants Lin.Sub Filter Topology

variable {L k K Ω : Lin} [World L] [Tensor k] [Tensor K] [Tensor Ω] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {ι : Type} [Finite ι] {A : L.Sub ι}

theorem GroundFieldExtension.rk_inf_eq {c G F : SubField L} (x : Maass.PPoint F Ω) (y : PartialFieldEmb F K) (j : SitedFieldEmbedding k Ω) (j' : SitedFieldEmbedding k K) (gen : c ⊔ G = F)
    (base : ∀ {ι : Type} [Finite ι] {C : L.Sub ι}, c C → ∃ D, x C = j D ∧ y C = j' D)
    (h : ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, G B → ∀ X, rk (x B ⊓ j X) = rk (y B ⊓ j' X)) (a : F A) (X) : rk (x A ⊓ j X) = rk (y A ⊓ j' X) := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨α, _, g, B, C, b, m, d⟩ := exists_normal_sup (gen.ge a) (half_pos e)
  obtain ⟨D, u, v⟩ := base m
  replace h := h b
  replace b := gen.le (SubField.sup_right b)
  replace m := gen.le (SubField.sup_left m)
  have inf : x (B ⊓ C) = x B ⊓ j D := eq_of_le_of_rk_le (u ▸ x.inf_le b m) (by rw [h, ← v, ← y.map_inf b m, x.rk_eq (F.inf b m), y.rk_eq (F.inf b m)])
  replace h (X) : rk (x (B ⊓ C) ⊓ j X) = rk (y (B ⊓ C) ⊓ j' X) := by simpa only [inf, y.map_inf b m, v, Hom.map_inf, inf_assoc] using h (D ⊓ X)
  replace b := F.inf b m
  generalize B ⊓ C = E at h b d
  replace h (X) : rk ((x E).map g ⊓ j X) = rk ((y E).map g ⊓ j' X) := by
    have p := h (X.comap g); have q := h (X.comap g ⊓ .ker g)
    simp only [Lin.Sub.ker, Hom.map_inf, Hom.map_comap, Lax.map_bot, ← inf_assoc] at p q
    simp only [← Lin.Sub.map_inf_comap]
    linarith [rk_exact g (x E ⊓ (j X).comap g), rk_exact g (y E ⊓ (j' X).comap g)]
  have m : F (E.map g) := F.map b
  have map : (x E).map g = x (E.map g) := eq_of_le_of_rk_le (x.map_le g b) (by rw [x.rk_eq m, ← y.rk_eq m, y.map_map g b]; simpa using (h ⊤).ge)
  rw [map, ← y.map_map g b] at h
  have p := abs_le.1 ((abs_rk_sub_le _ _).trans (dist_inf_inf (x A) (j X) (x (E.map g)) (j X)))
  have q := abs_le.1 ((abs_rk_sub_le _ _).trans (dist_inf_inf (y A) (j' X) (y (E.map g)) (j' X)))
  rw [dist_self] at p q
  exact abs_sub_le_iff.2 (by constructor <;> linarith [h X, x.dist_le a m, y.dist_eq a m])

variable [Integers.Large L] (N : Cover Θ Z)

theorem GroundFieldExtension.exists_small : ∃ 𝔽 : SmallField N, Small.HasLimitTypesAtInfinity 𝔽 ∧ N.field ≤ constants L ⊔ 𝔽.field :=
  let ⟨_, le, part, gen⟩ := Small.exists_generating_part N
  ((Small.eventually_hasLimitTypesAtInfinity N).and ((SmallField.eventually_ge part le).mono fun _ l => gen.trans (sup_le_sup_left l _))).exists

def translateRankTests : Set (RankTest L) := (GroundFieldExtension.exists_small N).choose.exists_partialFieldEmb_of_keepsRanks.choose

theorem countable_translateRankTests : (translateRankTests N).Countable := (GroundFieldExtension.exists_small N).choose.exists_partialFieldEmb_of_keepsRanks.choose_spec.1
theorem field_of_mem_farTests : ∀ t ∈ translateRankTests N, N.field t.2.2.2 := fun t m =>
  SmallField.le _ ((GroundFieldExtension.exists_small N).choose.exists_partialFieldEmb_of_keepsRanks.choose_spec.2.1 t m)

variable {N} [Complete k] (𝓔 : Enlargement N k K) {j : SitedFieldEmbedding k Ω}

theorem tendsto_far {ξ : Maass.PPoint N.field Ω} (keeps : KeepsRanks (fun X => ξ X) (translateRankTests N))
    (base : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ξ X = j (𝓔.base X)) (a : N.field A) (X : k.Sub ι) :
    Tendsto (fun z => rk (ξ (N.act z A) ⊓ j X)) (cocompact Z) (𝓝 (rk (𝓔.old A ⊓ 𝓔.const X))) := by
  obtain ⟨𝔽, ⟨tests, cover⟩, σ, eq⟩ : ∃ 𝔽 : SmallField N, (Small.HasLimitTypesAtInfinity 𝔽 ∧ N.field ≤ constants L ⊔ 𝔽.field) ∧
      ∃ σ : PartialFieldEmb 𝔽.field Ω, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), σ X = ξ X :=
    have h := GroundFieldExtension.exists_small N
    ⟨_, h.choose_spec, h.choose.exists_partialFieldEmb_of_keepsRanks.choose_spec.2.2 (ξ.restrict h.choose.le) keeps⟩
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 far => ?_
  let x z := ξ.comp (N.act z).toPPoint fun _ _ _ => N.act.mem z
  let y : Maass.PPoint N.field (FieldUltrapower 𝒰 Ω) := .ofLin (.ulim 𝒰 fun z => (x z).toPoint)
  have val {ι : Type} [Finite ι] {A : L.Sub ι} (a : N.field A) : y A = ulim 𝒰 fun z => ξ (N.act z A) := by simp [y, a]; rfl
  have lim {ι : Type} [Finite ι] {A : L.Sub ι} (a : N.field A) (X) :
      Tendsto (fun z => rk (ξ (N.act z A) ⊓ j X)) 𝒰 (𝓝 (rk (y A ⊓ (udiag 𝒰 Ω).comp j X))) := by
    have : HasLim fun z => ξ (N.act z A) := .of_imp (K := fun _ => L) (fun _ => A) fun z _ => (x z).on a
    rw [val a, SitedFieldEmbedding.comp_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]; exact tendsto_rk_ultralimit ..
  rw [← GroundFieldExtension.rk_inf_eq y 𝓔.old ((udiag 𝒰 Ω).comp j) 𝓔.const ((sup_le N.act.constants_le 𝔽.le).antisymm cover)
    (fun n => ⟨_, by simp [val (N.act.constants_le n), N.act.const _ n, base n], 𝓔.eq_const_base n⟩) (fun b X => ?_) a X]
  · exact lim a X
  have t := tests 𝓔.const j (ξ := 𝓔.old.restrict 𝔽.le) (ξ' := σ) (fun _ _ _ _ n => ⟨_, 𝓔.eq_const_base n, (eq _).trans (base n)⟩) b X
    (tendsto_id.mono_left far) (tendsto_id.mono_left far)
  simp only [eq] at t
  exact tendsto_nhds_unique (lim (𝔽.le b) X) ((tendsto_const_nhds.congr fun z => (𝓔.rk_act_inf z (𝔽.le b) X).symm).congr_dist t)

theorem exists_emb_of_stable {x : Point K Ω} (const : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), x (𝓔.const X) = j X)
    (keeps : KeepsRanks (fun X => x (𝓔.old X)) (translateRankTests N)) {φ : Z} (ne : Z.pos φ ≠ 0)
    (stable : ∀ ⦃ι : Type⦄ [Finite ι] (X Y : K.Sub ι), rk (x (𝓔.act φ X) ⊓ x (𝓔.act φ Y)) = rk (x X ⊓ x Y)) :
    ∃ σ : SitedFieldEmbedding K Ω, ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), σ X = x X := by
  have far : Tendsto (fun n : ℕ => φ ^ n) atTop (cocompact Z) := tendsto_cocompact_of_tendsto_dist_comp_atTop 1 <|
    tendsto_atTop_mono (fun n => le_trans (by simp) (Z.abs_pos_sub_le _ _)) (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 ne))
  have pairs {ι : Type} [Finite ι] {A : L.Sub ι} (a : N.field A) (X) : rk (x (𝓔.old A) ⊓ j X) = rk (𝓔.old A ⊓ 𝓔.const X) := by
    have same (n : ℕ) : rk (x (𝓔.old (N.act (φ ^ n) A)) ⊓ j X) = rk (x (𝓔.old A) ⊓ j X) := by
      induction n with
      | zero => rw [pow_zero, N.act.one_apply a]
      | succ n i => rw [← i, ← const, eq_comm, ← stable, 𝓔.act_const, 𝓔.act_original _ (N.act.mem _ a), pow_succ, N.act.mul_apply _ _ a]
    exact tendsto_const_nhds_iff.1 (((tendsto_far 𝓔 (ξ := (x.toPPoint ⊤).comp 𝓔.old.toPPoint fun _ _ _ _ => trivial) keeps
      (fun _ _ _ n => (congrArg (x ·) (𝓔.eq_const_base n)).trans (const _)) a X).comp far).congr same)
  have ranks {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (Y) : rk (Y.map f) ≤ rk ((x Y).map f) := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨α, _, A, C, a, h⟩ := GroundFieldExtension.exists_pair 𝓔 f Y (div_pos e three_pos)
    exact (h x j (const ·) (by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, pairs a, x.rk_eq]; linarith)).trans (by linarith)
  exact ⟨x.toSitedFieldEmbedding fun _ _ X Y => by simpa [← Lin.Sub.sup_eq_map] using ranks (.fst + .snd) (X.prod Y), fun _ _ _ => rfl⟩

def _root_.SteinbergRankThree.Origin.Stretch.stretchRankTests {O : Origin} {Θ : Integers.Theta O.L} (S : O.Stretch) (N : Cover Θ Z) : Set (RankTest S.L) :=
  (fun t => ⟨t.1, t.2.1, t.2.2.1, S.leg N t.2.2.2⟩) '' SteinbergForms.translateRankTests N

theorem _root_.SteinbergRankThree.Origin.Stretch.countable_stretchRankTests {O : Origin} {Θ : Integers.Theta O.L} (S : O.Stretch) (N : Cover Θ Z) : (S.stretchRankTests N).Countable :=
  (SteinbergForms.countable_translateRankTests N).image _

theorem GroundField.keepsRanks_leg_farTests [SteinbergRankThree.Datum] {O : Origin} {Θ : Integers.Theta O.L} {S : O.Stretch} {𝒱} (𝔊 : GroundField S 𝒱) {N : Cover Θ Z}
    (h : KeepsRanks (fun X => 𝔊.point X) (S.stretchRankTests N)) : KeepsRanks (fun X => 𝔊.leg N X) (translateRankTests N) := fun t m => by
  have a := field_of_mem_farTests N t m
  rw [← (S.leg N).rk_eq (N.field.map a), (S.leg N).map_map _ a]; exact h _ ⟨t, m, rfl⟩

theorem GroundField.Hom.keepsRanks [SteinbergRankThree.Datum] {O : Origin} {S : O.Stretch} {𝒱 s} {𝔊 𝔊' : GroundField S 𝒱} (f : 𝔊.Hom 𝔊')
    (h : KeepsRanks (fun X => 𝔊.point X) s) : KeepsRanks (fun X => 𝔊'.point X) s := fun t m =>
  (h t m).trans_eq (by simp only [point_apply, ← f.map_hat, ← GaussianFoundations.Hom.map_map, Emb.rk_eq])

end SteinbergForms
