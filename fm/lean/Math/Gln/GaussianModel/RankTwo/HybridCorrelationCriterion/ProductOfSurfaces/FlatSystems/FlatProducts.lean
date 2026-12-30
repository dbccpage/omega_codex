import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Projections
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.FunctionFieldExtension

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

namespace MultiSurfaceFunctions
variable {E : Lin} [Tensor E] {I J L ι : Type} {𝒰 : Ultrafilter I} {𝒱 : Ultrafilter J} {𝒲 : Ultrafilter L} [Finite ι] {ε : ℝ}

theorem one_sub_rk_sup {A B : E.Sub Unit} (i : Indep A B) : 1 - rk (A ⊔ B) = (1 - rk A) * (1 - rk B) := by
  have := rk_sup_pow i
  simp only [pow_unit, Nat.card_unique, Nat.cast_one] at this
  linarith

variable [Countable I] [Countable J] [Countable L] [Complete E]

theorem Flats.sup {F : SubField (FieldUltrapower 𝒰 E)} {G : SubField (FieldUltrapower 𝒱 E)} {l l' : Filter _} (h : Flats l) (h' : Flats l') [l.NeBot] [l'.NeBot]
    (p : F ≤ h.field (.id E)) (p' : G ≤ h'.field (.id E)) {a : SitedFieldEmbedding (FieldUltrapower 𝒰 E) (FieldUltrapower 𝒲 E)} {b : SitedFieldEmbedding (FieldUltrapower 𝒱 E) (FieldUltrapower 𝒲 E)}
    (ca : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), a (udiag _ E X) = udiag _ E X) (cb : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), b (udiag _ E X) = udiag _ E X)
    (generic : ∀ {ε B} X, Flat ε B → (1 - rk B) * (rk X - ε) ≤ exc (a X) (b B)) :
    ∃ (n : _) (H : Flats n), n.NeBot ∧ (∀ {P : _ → Prop}, (∀ᶠ A in l, ∀ᶠ B in l', P (a A ⊔ b B)) → ∀ᶠ X in n, P X) ∧ F.image a ⊔ G.image b ≤ H.field (.id E) := by
  obtain ⟨n, ev⟩ : ∃ n : Filter _, ∀ {P : _ → Prop}, (∀ᶠ X in n, P X) ↔ ∀ᶠ A in l, ∀ᶠ B in l', P (a A ⊔ b B) := ⟨l.bind fun A => l'.map (a A ⊔ b ·), Iff.rfl⟩
  have ind {ι : Type} [Finite ι] (Y : (FieldUltrapower 𝒲 E).Sub ι) : ∀ᶠ B in l', Indep Y (b B) :=
    let ⟨_, c, o⟩ := exists_on Y; (h'.off c).mono fun _ a => On.indep_compl o (b.on a)
  have H : Flats n := by
    refine ⟨fun {ε} e => ev.2 ((h.flat (half_pos e)).mono fun A f => ?_), fun c => ev.2 ((h.off c).mono fun A x => (h'.off c).mono fun B y => Class.sup _ (a.on x) (b.on y)),
      fun g s x => ev.2 (((h.perm g).eventually ((ev (P := (· ∈ s))).1 x)).mono fun A x => ((h'.perm g).eventually x).mono fun B x => by simpa using x)⟩
    filter_upwards [h'.flat (mul_pos (sub_pos.2 f.pos) (half_pos e)), ind (a A)] with B g i
    have r := one_sub_rk_sup i
    simp only [Emb.rk_eq] at r
    refine ⟨sub_pos.1 (r ▸ mul_pos (sub_pos.2 f.pos) (sub_pos.2 g.pos)), fun K => ?_⟩
    have x := generic (udiag _ E K ⊔ A) g
    have y := mul_le_mul_of_nonneg_left (f.le K) (sub_pos.2 g.pos).le
    rw [Hom.map_sup, ca] at x
    simp only [r, exc, sup_assoc, Emb.rk_eq] at x y ⊢
    linarith
  refine ⟨n, H, ⟨fun e => (ev.1 (eventually_false_iff_eq_bot.2 e)).exists.elim fun _ h => h.exists.elim fun _ => id⟩, ev.2, sup_le ?_ ?_⟩ <;>
    rintro ι _ _ ⟨Y, y, rfl⟩ ε e <;> refine ev.2 ?_
  · filter_upwards [p y ε e] with A ⟨C, x, r⟩
    obtain ⟨R, c, oC, oA, oY⟩ := Site.exists_large ((eventually_on (udiag 𝒲 E C)).and ((eventually_on (a A)).and (eventually_on (a Y))))
    filter_upwards [h'.off c] with B o
    replace o := b.on o
    refine ⟨C, ?_, by simpa using r⟩
    rw [← a.excess_hom_eq] at x
    simp only [SitedFieldEmbedding.uprod_id, SitedFieldEmbedding.id_apply, ca, Hom.map_sup, Lax.map_pow] at x ⊢
    rw [one_sub_rk_sup (by sites), pow_sup, sup_right_comm, a.rk_eq]
    refine (excess_mono₃ (le_sup_left (b := (b B).pow ι)) le_rfl).trans ?_
    rw [excess_sup_pow₂ (by sites) (by sites)]
    nlinarith [rk_le_one (b B)]
  filter_upwards [h.flat one_pos] with A f
  filter_upwards [p' y _ (mul_pos (sub_pos.2 f.pos) e), ind (a A)] with B ⟨C, x, r⟩ i
  refine ⟨C, ?_, by rw [Emb.rk_eq]; nlinarith [rk_nonneg A]⟩
  rw [← b.excess_hom_eq] at x
  simp only [SitedFieldEmbedding.uprod_id, SitedFieldEmbedding.id_apply, cb, Hom.map_sup, Lax.map_pow] at x ⊢
  rw [one_sub_rk_sup i, a.rk_eq, b.rk_eq]
  exact ((excess_mono₃ le_rfl (sup_le_sup_right (pow_mono le_sup_right) _)).trans x).trans_eq (by ring)

@[simp] theorem init_sysMap {k : Lin} [Tensor k] {n : ℕ} (j : Fin n) (X : Sys (Fun k)) : (init n k).sysMap ((Fun.value k j).sysMap X) = (Fun.value k j.castSucc).sysMap X := by
  obtain ⟨N, B, rfl⟩ := X.exists_rep; simp

end MultiSurfaceFunctions

namespace Multi
variable (A : Multi) (n : ℕ)

theorem field_succ : A.field (n + 1) = (A.field n).image (MultiSurfaceFunctions.init n A.k) ⊔ (A.S n).V.field.image (Fun.value A.k (.last n)) := by
  have c : (MultiSurfaceFunctions.init n _).comp (MultiSurfaceFunctions.const n A.k) = MultiSurfaceFunctions.const _ _ := by ext1; exact MultiSurfaceFunctions.init_const _
  have v (j) : (MultiSurfaceFunctions.init n _).comp (Fun.value A.k j) = Fun.value A.k j.castSucc := by ext1; exact MultiSurfaceFunctions.init_value ..
  simp only [field, (SubField.gc _).l_sup, (SubField.gc _).l_iSup, SitedFieldEmbedding.range, SubField.image_image, c, v, sup_assoc]
  exact congrArg _ (eq_of_forall_ge_iff fun _ => by simp only [iSup_le_iff, sup_le_iff, Fin.forall_fin_succ']; rfl)

theorem exists_flats : ∃ (l : _) (h : MultiSurfaceFunctions.Flats l), l.NeBot ∧ A.field n ≤ h.field (.id A.k) ∧ ∀ᶠ B in l, A.field n B ∧
    ∃ Z : Fin n → Sys (Fun A.k), (∀ j, (Z j).Over (A.S j).V.const (A.S j).V.field) ∧ ∏ j, (Fun.value A.k j).sysMap (Z j) = sys ⊤ B := by
  induction n with
  | zero =>
    have h : MultiSurfaceFunctions.Flats (pure (⊥ : (MultiSurfaceFunctions 0 A.k).Sub Unit)) := ⟨fun e => ⟨by simp, fun K => by simp [excess_eq_rank_sub_rank_inf₂, e.le]⟩, by simp, by simp⟩
    exact ⟨_, h, inferInstance, field_le (fun _ _ => h.const) (·.elim0), eventually_pure.2 ⟨Class.bot _, 1, by simp, rfl⟩⟩
  | succ n ih =>
    obtain ⟨l, h, _, p, m⟩ := ih
    obtain ⟨l', h', _, m', p'⟩ := (MultiSurfaceFunctions.isFunctions_surf (A.S n)).flats
    refine (h.sup h' p p' MultiSurfaceFunctions.init_const (Fun.value_const (.last n)) fun {ε B} X f => ?_).imp fun _ ⟨H, ne, ev, le⟩ =>
      ⟨H, ne, A.field_succ n ▸ le, ev (m.mono fun X ⟨x, Z, z, e⟩ => ?_)⟩
    swap
    · obtain ⟨R, c, o⟩ := exists_on X
      filter_upwards [m', h'.off c, h'.flat one_pos] with B b i f
      refine ⟨A.field_succ n ▸ Class.sup _ (SubField.sup_left ⟨X, x, rfl⟩) (SubField.sup_right ⟨B, b, rfl⟩), Fin.snoc Z (sys ⊤ B), ?_, ?_⟩
      · simpa [Fin.forall_fin_succ', z, b] using f.pos
      replace e := congrArg (MultiSurfaceFunctions.init n A.k).sysMap e
      simp only [map_prod, MultiSurfaceFunctions.init_sysMap] at e
      simp [Fin.prod_univ_castSucc, e, sys_mul (Class.top _) ((MultiSurfaceFunctions.init n A.k).on o) (Class.top _) ((Fun.value A.k (.last n)).on i)]
    obtain ⟨x, _, rfl⟩ := exists_ultralimit_eq X
    obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq B
    rw [Fun.value_ultralimit, MultiSurfaceFunctions.init_ultralimit]
    refine le_of_forall_lt_imp_le_of_dense fun r l => ge_of_tendsto (tendsto_exc_ultralimit ..) (Fun.eventually_tuples.2 ?_)
    filter_upwards [(((tendsto_rk_ultralimit _ x).sub_const ε).const_mul _).eventually_const_lt l] with z l
    simpa using (tendsto_exc_ultralimit _ (fun _ => x z) y).eventually_const_le (l.trans_le (by simpa using f.le (x z)))

theorem isFunctions : MultiSurfaceFunctions.IsFunctions (A.field n) := let ⟨l, h, b, p, m⟩ := A.exists_flats n; ⟨le_sup_left, l, h, b, m.mono fun _ => And.left, p⟩

theorem swaps : (MultiSurfaceFunctions.const n A.k).range.Swaps (A.field n) := (A.isFunctions n).fieldOver_id ▸ (A.isFunctions n).swaps (.id _)

end Multi
end RankTwoForms.Hybrid
