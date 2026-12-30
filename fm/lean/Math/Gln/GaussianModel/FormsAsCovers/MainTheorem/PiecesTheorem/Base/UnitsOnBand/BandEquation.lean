import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.RatioDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.IntersectionValue
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.GenericCommutation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.RelationValues
import Gln.GaussianModel.AllRanks.Heights.Embeddings
import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.OrderProperties
import Gln.GaussianModel.RankTwo.Descent.Sides.LatticePlacement
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory Powers Powers.Bands
open Maass (GraphIso tiltHt)
open Grand (Arith thetaCode)
open Grand.Volume (Exact)
variable {Ω : Lin} [Tensor Ω] {ι : Type} [Finite ι] {γ ε : ℝ}

theorem tilt_rel {L : Lin} [World L] [Arith L] [Complete Ω] [Products Ω] {F : CoverField L} [Closed.IsCover F] (E : Closed.Surface Ω F) [Exact E.k] {B : F.Sq.Sub (Unit ⊕ Unit)}
    (g : 0 < γ) (g1 : γ < 1) (r : rk B ≤ 3 / 2) (h : tiltHt 1 (F.sight B) ≤ γ ^ 2 / 2) : tiltHt 1 ((E.height true).emb (E.σ B)) ≤ 56 * γ := by
  obtain ⟨⟨T, t, o⟩, Φ, p, c⟩ := And.intro (exists_on B) ((Exact.rich F.sqConsts).packings (Unit ⊕ Unit))
  obtain ⟨U, u, o'⟩ := exists_on Φ
  obtain ⟨π, -, d⟩ := exists_copy Set.countable_empty u t (by simp)
  replace p := p.hom (perm π).toHom; replace c := SubField.perm_mem _ π c; replace o' := (on_image_perm (g := π)).2 o'
  have eq {A : Lin} [World A] (f : SitedFieldEmbedding F.Sq A) (c : Neutral (f (perm π Φ))) : tiltHt 1 (f (pack (perm π Φ) B)) = tiltHt 1 (f B) / 2 := by
    rw [Hom.map_pack, Grand.tiltHt_pack zero_le_one (p.hom f.toHom) c (On.indep (f.on o) (f.on o') d)]; norm_num
  have rank := p.rk_pack (On.indep o o' d); have z := rk_nonneg B
  norm_num at rank
  have low := ((E.curve true).tiltHt_eq one_pos _).trans_le (E.tilt_le true one_pos g g1 (Y := pack (perm π Φ) B) (by linarith)
    ((eq F.sight (F.height₁.neutral c)).trans_le (by rw [rank]; nlinarith [pow_pos g 2])))
  replace low : tiltHt 1 ((E.height true).emb (E.σ B)) / 2 ≤ _ := (eq ((E.height true).emb.after E.σ fun _ _ _ => trivial) ((E.height true).neutral (E.const c))).ge.trans low
  rw [rank] at low; nlinarith

theorem nearIso_comp {A B : Ω.Sub (Unit ⊕ Unit)} (a : NearIso A 0) (b : NearIso B 0) : NearIso (A.relComp B) 0 := by
  have iso {X : Ω.Sub (Unit ⊕ Unit)} (x : NearIso X 0) : X.relPreimage ⊤ = ⊤ ∧ X.relPreimage ⊥ = ⊥ ∧ X.relImage ⊥ = ⊥ := by
    rw [relPreimage_top, relPreimage_bot, relImage_bot]
    exact ⟨eq_of_le_of_rk_le le_top (by simp; linarith [Maass.Falls.rk_fst_inr X, x.1, x.2.2]), rk_eq_zero.1 (x.2.1.antisymm (rk_nonneg _)), rk_eq_zero.1 (x.2.2.antisymm (rk_nonneg _))⟩
  rw [Bands.NearIso, Maass.Falls.rk_fst_inr, ← relPreimage_top, ← relPreimage_bot, ← relImage_bot]; simp [iso a, iso b]

theorem rk_slack_comp (A B : Ω.Sub (Unit ⊕ Unit)) : rk ((A.relComp B).comap .inr) ≤ rk (A.comap .inr) + rk (B.comap .inr) := by
  have : (A.relComp B).comap .inr ≤ (A ⊓ (B.comap .inr).comap .fst).map .snd := fun _ m =>
    mem_map_snd.2 ((rel_relComp.1 (Maass.mem_comap_inr.1 m)).imp fun _ h => ⟨h.2, rel_comap_fst.2 (Maass.mem_comap_inr.2 h.1)⟩)
  grw [this, rk_map_le, Maass.Falls.rk_fst_inr, Lin.Sub.map_le_iff.2 inf_le_right, inf_le_left, add_comm]

variable {L L₁ : Lin} [World L] [Arith L] [World L₁] [Sheaves L₁] [Places L₁] {Y : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y} {S : Realisation M L₁} {ψ ψ' : Y → ℝ}

structure Sight (kit : FactorDiagonalFamily S.curve) (p : Copy L₁ L) where
  {Ω L₂ : Lin}
  [tensor : Tensor Ω] [complete : Complete Ω] [products : Products Ω] [world : World L₂] [sheaves : Sheaves L₂] [places : Places L₂]
  {R : Realisation (absolute L) L₂}
  {k : SubField Ω}
  [exact : Exact k]
  {σ : SitedFieldEmbedding (CoverField.of (absolute L)).Sq Ω}
  H : ContainsCurveConstants R k σ
  {G : Type}
  [group : Group G] [topology : TopologicalSpace G]
  {z : Zone (Weil L) G}
  {m : ℕ}
  b : z.OddSiteBox R.curve m
  g : CurveEmbeddingData kit R.curve
  copies ⦃ι : Type⦄ [Finite ι] (X : L₁.Sub ι) : (g.dom X ↔ p.dom X ∧ M.field (p X)) ∧ g.emb X = R.ext (p X)

namespace Sight
attribute [instance] tensor complete products world sheaves places exact group topology
variable {kit : FactorDiagonalFamily S.curve} {p : Copy L₁ L} (s : Sight kit p) {χ : Weil L → ℝ}

abbrev D := s.H.doubled
abbrev φ := s.b.val s.D
abbrev ideal (χ : Weil L → ℝ) := s.D.leg false (s.b.ideal χ)
def emb : SitedFieldEmbedding (CoverField.of M).Sq s.Ω := s.σ.comp (Closed.toClosure _)

theorem emb_leg (b) (A : (CoverField.of M).lin.Sub ι) : s.emb (Closed.leg _ b A) = s.H.leg b (old s.R (Closed.intoClosure _ A)) :=
  (congrArg (s.σ ·) (Closed.toClosure_leg ..)).trans (s.H.leg_eq_closed_leg ..).symm

theorem narrow {B : (CoverField.of M).Sq.Sub (Unit ⊕ Unit)} (g : 0 < γ) (g1 : γ < 1) (r : rk B ≤ 3 / 2) (h : tiltHt 1 ((CoverField.of M).sight B) ≤ γ ^ 4 / 2) :
    rk ((s.emb B).map .fst) ≤ rk ((s.φ (s.emb B)).map .fst) + 338 * γ := by
  have E : Closed.IsGeneric s.k s.emb := s.H.isGeneric.restrict _
  have low := tilt_rel E.surface (sq_pos_of_pos g) (by nlinarith) r (h.trans_eq (by ring)); have e : 0 < 56 * γ := by positivity
  replace low := ((Maass.tiltHt_mono g.le g1.le _).trans low).trans_eq (show _ = 56 * γ * γ by ring)
  have := s.H.rk_map_le_slow (X := s.emb B) E.surface (s.k ⊔ s.emb.range).incl (Closed.intoClosure _) le_rfl (SubField.incl_inclusion (CoverField.of M).le_closure)
    (fun b _ _ A => (E.incl_surface _).trans (s.emb_leg b A)) s.b (.fst : Mat _ Unit) g e ⟨E.surface.σ B, (dist_eq_zero.2 (E.incl_surface B)).trans_le e.le, low⟩
  grw [this, div_le_self (by positivity) (by simp [s.b.width])]; simp; linarith

theorem leg_back {X : L₁.Sub ι} (x : p.dom X ∧ (CoverField.of M).incl (back M p X) = p X) : s.g.dom X ∧ ∀ b, s.emb (Closed.leg _ b (back M p X)) = s.g.leg s.D b X := by
  have d := (s.copies X).1.2 ⟨x.1, x.2 ▸ M.field.incl_mem _⟩
  refine ⟨d, fun b => (s.emb_leg ..).trans (congrArg (s.H.leg b ·) ((funs s.R.curve).incl.eq_iff.1 ?_))⟩
  exact ((incl_eq_ext_incl ..).trans (congrArg (s.R.ext ·) ((SubField.incl_inclusion (CoverField.of M).le_closure _).trans x.2))).trans
    (((funs s.R.curve).incl_toLin (s.g.mem_alg d)).trans (s.copies X).2).symm

theorem exc_ratio_of_graphIso {n i N : ℕ} {Φ Ψ : L₁.Sub (Fin N ⊕ Unit)} {X X' : L₁.Sub Unit} (q : IsProfile χ) (le : χ ≤ s.b.ψ) (x : s.g.dom X) (x' : s.g.dom X') (a : s.g.dom Φ)
    (a' : s.g.dom Ψ) (iso : GraphIso Φ ⊥ (X.pow _) ⊥ ⊤) (iso' : GraphIso Ψ ⊥ (X'.pow _) ⊥ ⊤) (far : ∀ u, χ u ≠ 0 → (kit.F n).K (Y.shift (s.g.q u) (kit.α i)) ⊓ X' = ⊥) :
    letI R := s.φ (ratio ((s.D.leg true (s.g.row n (kit.α i))).pow _) (s.g.leg s.D false Φ) (s.g.leg s.D false Ψ))
    R.relImage (s.ideal χ) ≤ s.ideal χ ∧
      exc (R.map .snd) (s.ideal χ) ≤ N * exc (TestsBoundedBy.move s.b.j (s.g.leg s.D false X)) (s.D.leg false (s.b.jet (s.g.row n (kit.α i))) ⊔ s.ideal χ) := by
  have fast (Φ : L₁.Sub (Fin N ⊕ Unit)) : s.φ (s.g.leg s.D false Φ) = TestsBoundedBy.move s.b.j (s.g.leg s.D false Φ) := (s.b.extends_val s.D).fast (s.D.plane.fast_mem _)
  have slow : s.φ (s.D.leg true (s.g.row n (kit.α i))) = s.D.leg false (s.b.jet _) := (s.b.extends_val s.D).slow _
  have y := (kit.diagonal i).thin.1
  have val {Φ : L₁.Sub (Fin N ⊕ Unit)} {X} (a : s.g.dom Φ) (h : GraphIso Φ ⊥ X ⊥ ⊤) : GraphIso (s.φ (s.g.leg s.D false Φ)) ⊥ (TestsBoundedBy.move s.b.j (s.g.leg s.D false X)) ⊥ ⊤ := by
    simpa only [fast, Lax.map_bot, Lax.map_top] using (graphIso_val (s.g.leg s.D false).toPHom a h).hom (TestsBoundedBy.move s.b.j).toHom
  refine (exc_ratio_value_le _ (val a iso) (val a' iso') ((fast Φ).symm ▸ s.b.indep s.D ..) ((fast Ψ).symm ▸ s.b.indep s.D ..) ?_).imp_right (·.trans_eq ?_) <;>
    rw [Lax.map_pow, slow, ← pow_sup]
  · rw [(s.g.leg ..).map_pow x', Lax.map_pow, ← pow_inf]
    refine Lin.Sub.pow_mono ?_
    have := s.b.rk_layer_le s.D (s.g.row n (kit.α i)) (C := s.g.leg s.D false X') IsOpenProfile.zero.profile q q.1 le inf_le_left inf_le_right
    have zero (u) : χ u * rk (s.D.leg false (translate s.R.curve u (s.g.row n (kit.α i))) ⊓ s.g.leg s.D false X') = 0 := mul_eq_zero.2 <| or_iff_not_imp_left.2 fun ne => by
      rw [show translate s.R.curve u _ = s.g.row n (Y.shift (s.g.q u) (kit.α i)) from (funs s.R.curve).incl.eq_iff.1 (by
        rw [incl_translate, s.g.incl_row n y, s.g.incl_row n (y.shift _)]; exact s.g.tr n u y)]
      exact (congrArg rk ((s.g.leg s.D false).map_inf (s.g.mem_K n (y.shift _)) x')).symm.trans (by simp [far u ne])
    simp only [zero, Pi.zero_apply, zero_mul, add_le_add_iff_right, mul_le_mul_iff_right₀ s.b.pos, BandWithDisjointSites.part, BandWithDisjointSites.ideal_zero, Lax.map_top, pow_unit, inf_top_eq] at this
    replace this := (eq_of_le_of_rk_le inf_le_left this).ge
    intro _ ⟨m, c⟩
    obtain ⟨u, a, v, i, rfl⟩ := Lin.Sub.mem_sup.1 m
    exact add_mem (this ⟨a, Lin.Sub.mem_sup.2 ⟨_, c, _, neg_mem i, by simp⟩⟩).2 i
  rw [(s.g.leg ..).map_pow x, Lax.map_pow, excess_pow, Nat.card_fin]

def Cuts (ψ : Y → ℝ) (ε r : ℝ) (B : (CoverField.of M).Sq.Sub (Unit ⊕ Unit)) : Prop := (s.φ (s.emb B)).comap .inr ≤ ⊥ ∧ ∀ ⦃χ⦄, IsProfile χ → χ ≤ s.b.ψ →
  (χ ≤ s.g.scale • ψ ∘ s.g.q → exc ((s.φ (s.emb B)).map .snd) (s.ideal χ) ≤ ε) ∧
    ((∀ u y, χ u ≠ 0 → dist y (s.g.q u) ≤ r → ψ y = 0) → (s.φ (s.emb B.relSymm)).relImage (s.ideal χ) ≤ s.ideal χ)

variable (M p) in
abbrev Back (X : L₁.Sub ι) : Prop := p.dom X ∧ (CoverField.of M).incl (back M p X) = p X

theorem cuts {n i N : ℕ} {Φ Ψ : L₁.Sub (Fin N ⊕ Unit)} {X : L₁.Sub Unit} {r : ℝ} (x : Nice ψ) (thin : 1 / (i + 1) ≤ r) (wide : mass ψ + mass (kit.α i) ≤ n)
    (unit : N * mass (kit.α i) = n + 1) (iso : GraphIso Φ ⊥ (((kit.F n).K ψ ⊓ (kit.F n).T (mass ψ + mass (kit.α i))).pow _) ⊥ ⊤) (iso' : GraphIso Ψ ⊥ (X.pow _) ⊥ ⊤)
    (all : ∀ u, (kit.F n).K (Y.shift u (kit.α i)) ⊓ X = ⊥) (c₁ : Back M p (((kit.F n).K (kit.α i)).pow (Fin N))) (c₂ : Back M p Φ) (c₃ : Back M p Ψ) (c₄ : Back M p X)
    (c₅ : Back M p ((kit.F n).K ψ ⊓ (kit.F n).T (mass ψ + mass (kit.α i)))) (into : ∀ ⦃ξ χ⦄, IsProfile ξ → IsProfile χ → ξ ≤ χ → χ ≤ s.b.ψ → χ - ξ ≤ s.g.scale • ψ ∘ s.g.q →
      exc (TestsBoundedBy.move s.b.j (s.g.row n ψ) ⊓ s.b.ideal ξ) (s.b.jet (s.g.row n (kit.α i)) ⊔ s.b.ideal χ) ≤ ε * (1 - rk (s.g.row n (kit.α i)))) :
    s.Cuts ψ ε r (ratio ((CoverField.of M).leg₁ (back M p (((kit.F n).K (kit.α i)).pow _))) ((CoverField.of M).leg₂ (back M p Φ)) ((CoverField.of M).leg₂ (back M p Ψ))) := by
  replace c₁ := s.leg_back c₁; replace c₂ := s.leg_back c₂; replace c₃ := s.leg_back c₃; replace c₄ := s.leg_back c₄; replace c₅ := s.leg_back c₅
  have diag := kit.diagonal i
  have eq (K : Lin.Sub _ (Fin N)) (Φ Ψ) : s.emb (ratio K Φ Ψ) = ratio (s.emb K) (s.emb Φ) (s.emb Ψ) := by simp only [Bands.ratio, Hom.map_relComp, Hom.map_relSymm, Hom.map_comap]
  have e₁ : s.emb ((CoverField.of M).leg₁ _) = (s.D.leg true (s.g.row n (kit.α i))).pow _ := (c₁.2 true).trans ((s.g.leg ..).map_pow (s.g.mem_K n diag.thin.1))
  have e₂ : s.emb ((CoverField.of M).leg₂ _) = _ := c₂.2 false; have e₃ : s.emb ((CoverField.of M).leg₂ _) = _ := c₃.2 false
  rw [Sight.Cuts, Hom.map_relSymm, eq, e₁, e₂, e₃]
  refine ⟨?_, fun χ q top => ⟨fun low => ?_, fun far => ?_⟩⟩
  · simpa [relImage_bot, Sight.ideal] using (s.exc_ratio_of_graphIso s.b.profile le_rfl c₅.1 c₄.1 c₂.1 c₃.1 iso iso' fun _ _ => all _).1
  · refine (s.exc_ratio_of_graphIso q top c₅.1 c₄.1 c₂.1 c₃.1 iso iso' fun _ _ => all _).2.trans ?_
    replace into := into IsOpenProfile.zero.profile q q.1 top (by simpa)
    rw [s.b.ideal_zero, inf_top_eq, ← (s.D.leg false).excess_hom_eq, Hom.map_sup, map_move] at into
    refine (mul_le_mul_of_nonneg_left ((excess_mono₃ ((TestsBoundedBy.move _).mono ((s.g.leg ..).mono c₅.1 (s.g.mem_K n x.1) inf_le_left)) le_rfl).trans into) (by simp)).trans_eq
      (mul_left_cancel₀ n.cast_add_one_ne_zero ?_)
    linear_combination ε * (N * s.g.corank_eq (n := n) diag.thin.1 (by linarith [mass_nonneg x.1]) + unit)
  rw [show ∀ (K : s.Ω.Sub (Fin N)) Φ Ψ, (ratio K Φ Ψ).relSymm = ratio K Ψ Φ from fun _ _ _ => rel_ext fun _ _ => by
    simp only [rel_relSymm, rel_ratio]; constructor <;> exact fun ⟨a, b, x, y, k⟩ => ⟨b, a, y, x, by simpa using neg_mem k⟩]
  refine (s.exc_ratio_of_graphIso q top c₄.1 c₅.1 c₃.1 c₂.1 iso' iso fun u ne => ?_).1
  have t := diag.thin.1.shift (s.g.q u)
  rw [inf_left_comm, ← inf_assoc, ← K_add _ x.1 t fun y => or_iff_not_imp_right.2 fun h => far u y ne
    (by simpa using (dist_mul_right (y * (s.g.q u)⁻¹) 1 (s.g.q u)).trans_le ((diag.thin.3 h).trans thin))]
  exact (kit.F n).K_inf_T_eq_bot (x.1.add t) (by linarith [kit.width n]) (by rw [mass_add x.1 t, mass_shift])
end Sight

variable (kit : FactorDiagonalFamily S.curve) (rich : (consts S.curve).Rich)
include rich

theorem FactorDiagonalFamily.exists_factors (x : Nice ψ) (heavy : 0 < mass ψ) (e : 0 < ε) {r} (r0 : 0 < r) : ∀ᶠ o : S.curve.Point in S.curve.generic, ∃ (J : Type) (_ : Countable J) (B : J → _),
    (∀ j, ∃ A t, Tied S A (B j) t ∧ ∀ᶠ y : S.curve.Point in S.curve.generic, NearIso (A y) 0 ∧ HasDiv (y.graph ψ - o.graph ψ) (A y) (5 * ε)) ∧
      ∀ᶠ p in S.ext.copies, ∀ s : Sight kit p, ∃ j, s.Cuts ψ ε r (B j p) := by
  obtain ⟨I, h⟩ := eventually_atTop.1 (kit.eventually_ratio rich x heavy e)
  choose J h using fun i : Set.Ici I => eventually_atTop.1 (h i i.2)
  choose N Φ unit a iso div using fun j : Σ i, Set.Ici (J i) => h j.1 j.2 j.2.2
  filter_upwards [eventually_countable_forall.2 div] with o div
  choose X c iso' all using fun j => (div j).1
  have y (j) := Class.pow (κ := Fin (N j)) _ ((kit.F j.2).alg_K (kit.α j.1)); have a' (j) := S.curve.alg_of_const (o.const (Φ j))
  have t (j) := (Tied.right (a' j)).relComp (((Tied.left (R := S) (y j) (Class.pow _ ((kit.F j.2).bundle_kernel_of_finite (kit.diagonal j.1).fin))).comap (.fst - .snd)).relComp (Tied.right (a j)).relSymm)
  refine ⟨_, inferInstance, _, fun j => ⟨_, _, t j, (div j).2.mono fun y h => by rwa [y.map_const (o.const _)]⟩, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun j => (incl_back S (y j)).and <| (incl_back S (a j)).and <| (incl_back S (a' j)).and <| (incl_back S (S.curve.alg_of_const (c j))).and <|
    incl_back S (Class.inf _ ((kit.F j.2).alg_K ψ) (S.curve.alg_of_const ((kit.F j.2).const_T (mass ψ + mass (kit.α j.1)))))] with p dom s
  obtain ⟨i, into, l, thin⟩ := ((s.g.eventually_into s.b.toBandWithDisjointSites (s.g.scale_mem (s.g.bddAbove s.D)) x e).and ((eventually_ge_atTop I).and (FactorDiagonalFamily.eventually_le r0))).exists
  obtain ⟨n, into, l', wide⟩ := (into.and ((eventually_ge_atTop (J ⟨i, l⟩)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass ψ + mass (kit.α i))))).exists
  let j : Σ i, Set.Ici (J i) := ⟨⟨i, l⟩, n, l'⟩
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := dom j
  have := s.cuts x thin wide (unit j) (iso j) (iso' j) (all j) c₁ c₂ c₃ c₄ c₅ into
  unfold Bands.ratio at this; exact ⟨j, this⟩

theorem FactorDiagonalFamily.vanishes (pos : 0 < γ) : ∃ ε > 0, ∀ {A B t ψ ψ' V}, Tied S (ι := Unit ⊕ Unit) A B t → Nice ψ → Nice ψ' → 0 < mass ψ → 0 < mass ψ' → Disjoint (tsupport ψ) (tsupport ψ') →
    (∀ᶠ y : S.curve.Point in S.curve.generic, S.curve.Alg (A y) ∧ NearIso (A y) ε ∧ HasDiv (y.graph ψ - y.graph ψ' + V) (A y) ε) →
    ∀ᶠ p in S.ext.copies, ∀ (s : Sight kit p) ⦃χ⦄, IsProfile χ → χ ≤ s.b.ψ → χ ≤ s.g.scale • ψ ∘ s.g.q → exc ((s.φ (s.emb (B p))).map .snd) (s.ideal χ) ≤ γ := by
  obtain ⟨δ, d, half, small⟩ : ∃ δ > 0, δ ≤ 1 / 4 ∧ δ ≤ γ / 344 := ⟨_, lt_min (by simp) (by linarith), min_le_left .., min_le_right ..⟩
  have four : δ ^ 4 ≤ 1 := pow_le_one₀ d.le (by linarith)
  obtain ⟨ε, e, le, tiny⟩ : ∃ ε > 0, ε ≤ δ ∧ ε ≤ (δ ^ 4 / 40) ^ 2 / 12 := ⟨_, lt_min d (by positivity), min_le_left .., min_le_right ..⟩
  refine ⟨ε, e, fun {A B t ψ ψ' V} tied x x' heavy hyp397 apart has => ?_⟩
  obtain ⟨r, r0, far⟩ := apart.exists_cthickenings x.1.3 (isClosed_tsupport _)
  obtain ⟨o, ⟨alg, iso, div⟩, ⟨J, _, C, f, cut⟩, J', _, C', f', cut'⟩ := (has.and ((kit.exists_factors rich x heavy e r0).and (kit.exists_factors rich x' hyp397 e r0))).exists
  choose F _ t f using f; choose F' _ t' f' using f'
  have w := Tied.left (R := S) alg div.1
  filter_upwards [cut, cut', tied.nearIso (has.mono fun _ h => h.2.1), w.nearIso (.of_forall fun _ => iso),
    eventually_countable_forall.2 fun j => (t j).nearIso ((f j).mono fun _ => And.left), eventually_countable_forall.2 fun j => (t' j).nearIso ((f' j).mono fun _ => And.left),
    eventually_countable_forall.2 fun j : J × J' => (((t' j.2).relSymm.relComp (t j.1)).relSymm.relComp (tied.relComp w.relSymm)).tilt (η := δ ^ 4 / 40) rich (by positivity)
      (by linarith) <| (has.and ((f j.1).and (f' j.2))).mono fun y h => by
        have := (h.2.2.2.relSymm.relComp h.2.1.2).relSymm.relComp (h.1.2.2.relComp div.relSymm)
        rw [show -(-(y.graph ψ' - o.graph ψ') + (y.graph ψ - o.graph ψ)) + (y.graph ψ - y.graph ψ' + V + -(o.graph ψ - o.graph ψ' + V)) = 0 by abel] at this
        exact this.ht_le.trans (by linarith)] with p cut cut' u w a a' height s χ q top low
  obtain ⟨⟨j, slack, cut⟩, j', -, cut'⟩ := And.intro (cut s) (cut' s)
  replace cut := (cut q top).1 low
  replace cut' := (cut' q top).2 fun u y ne l => image_eq_zero_of_notMem_tsupport fun m => far.notMem_of_mem_left (Metric.mem_cthickening_of_dist_le y (s.g.q u) _ _
    (subset_tsupport _ (right_ne_zero_of_mul (((q.1 u).lt_of_ne' ne).trans_le (low u)).ne')) l) (Metric.self_subset_cthickening _ m)
  have emb {X ε} (h : NearIso X ε) : NearIso (s.emb X) ε := by simpa only [Bands.NearIso, ← Hom.map_comap, Emb.rk_eq] using h
  have slow := exc_image_le_of_nearIso s.φ (s.emb (B p)) (emb w) <| (emb w).2.2.trans_eq' <| by
    rw [show s.emb ((CoverField.of M).leg₁ _) = _ from s.emb_leg true _, show s.φ (s.H.leg true _) = (s.b.place s.D).slow _ from (s.b.extends_val s.D).slow _]
    simp only [← Hom.map_comap, Emb.rk_eq]
  obtain ⟨rank, close⟩ := exc_range_of_nearIso_zero s.φ (emb (nearIso_comp (FormsAsCovers.Cover.Hartogs.nearIso_relSymm (a' j')) (a j))) ((rk_slack_comp ..).trans (add_le_add (emb u).2.2 (FormsAsCovers.Cover.Hartogs.nearIso_relSymm (emb w)).2.2))
  specialize height (j, j'); dsimp only at height
  generalize (CoverField.of M).leg₁ (back M p (A o)) = W at height rank close slow
  simp only [← Hom.map_relComp, ← Hom.map_relSymm, Emb.rk_eq] at rank close slow
  have narrow := s.narrow d (by linarith) (rank.trans (by linarith)) (height.trans (by linarith))
  have main : exc ((s.φ (s.emb ((C' j' p).relSymm.relComp (C j p)))).map .snd) (s.ideal χ) ≤ ε := by
    grw [Hom.map_relComp, val_relComp s.φ (inf_le_left.trans slack), ← relImage_top, relImage_relComp, relImage_top, excess_mono₃ le_rfl cut', RankTwoForms.Descent.Sides.excess_relImage_le, cut]
  have trans {X Y Z : s.Ω.Sub Unit} {a b} (h : exc X Y ≤ a) (k : exc Y Z ≤ b) : exc X Z ≤ a + b := by linarith [excess_triangle₄ X Y Z]
  have := trans slow (trans close main)
  linarith

end FormsAsCovers.Summit.Prime
