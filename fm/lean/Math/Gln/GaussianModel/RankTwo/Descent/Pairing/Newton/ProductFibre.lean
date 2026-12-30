import Gln.GaussianModel.RankTwo.Descent.Pairing.Newton.UnknownFactor
import Gln.GaussianModel.RankTwo.Descent.Sides.Defs
import Gln.GaussianModel.RankTwo.Descent.Modules.Basic
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Descent.Newton
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter ValuedField Points Presented
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Y : Presented K S}
  {M : Y.Fibre f} {Q : Quadrics S f} {m : Lattices.Lat → ℝ} {Λ Λ' ε : ℝ} {U : Set Lattices.Lat} {s : Multiset Member} {T : Set Site}

theorem fills_of_perm {C A} {g : Equiv.Perm Site} (fix : ∀ s ∈ M.sites, g s = s) (h : M.Fills Q (g '' T) (perm g C) (perm g A) Λ m ε) :
    M.Fills Q T C A Λ m ε := fun U N N' J R B a b G D δ T' u c d oR oB oa ob oG oD iso va vb lG lD t => by
  have e (X : Ω.Sub Unit) : fnOver S f (perm g X) = perm g (fnOver S f X) := (fnEmb S f).map_perm g X
  have k := h U (perm g N) (perm g N') (perm g J) (perm g R) (perm g B) (fun z => perm g (a z)) (fun z => perm g (b z)) (perm g G) (perm g D) δ _ u
    (c.image g) ((Set.disjoint_image_iff g.injective).2 d) (On.image oR g) (On.image oB g)
    (fun z => by simpa only [Set.image_sdiff g.injective, Site.image_of_fix fix] using On.image (oa z) g) (fun z => On.image (ob z) g) (On.image oG g)
    (by simpa only [Equiv.image_compl, Site.image_of_fix fix] using On.image oD g) (by simpa using iso.hom (perm g).toHom)
    (e A ▸ va.copy g) (e B ▸ vb.copy g) (by rwa [red.map_perm, Emb.le_iff]) (by rwa [red.map_perm, Emb.le_iff])
    (by simpa only [Hom.map_sup] using M.perm t fun s i => fix s (M.subset i))
  rw [← On.fixed M.on_basis fix, ← On.fixed (M.iso.target ▸ Class.map _ M.on_basis : On M.sites M.source) fix] at k
  simpa only [e, SitedFieldEmbedding.map_perm, ← Hom.map_relImage, red.map_perm, ← Hom.map_sup, ← Hom.map_inf, Emb.excess_hom_eq, Emb.rk_eq] using k

theorem exists_fills (h : M.HasDim Q s Λ m ε) (c : T.Countable) : ∃ V A, V.Countable ∧ Disjoint (M.sites ∪ T) V ∧ On V A ∧
    Maass.sys ⊤ A = S.prod s ∧ M.Fills Q (M.sites ∪ V) (red M.source) A Λ m ε := by
  obtain ⟨V, A, v, d, o, e, h⟩ := h
  obtain ⟨g, fix, d⟩ := exists_copy M.countable v (M.countable.union c) d
  have inv : ∀ s ∈ M.sites, g⁻¹ s = s := fun s i => by rw [Equiv.Perm.inv_eq_iff_eq, fix s i]
  refine ⟨_, _, v.image g, d, On.image o g, by rw [← e, ← sys_perm g ⊤ A, Lax.map_top], fills_of_perm inv ?_⟩
  rw [Set.image_union, Site.image_of_fix inv, On.fixed (red.on (M.iso.target ▸ Class.map _ M.on_basis : On M.sites M.source)) inv]
  simpa using h

variable (M Q) in
structure Factor where
  (N N' J : K.Sub Unit)
  R : K.Sub (Unit ⊕ Unit)
  B : Ω.Sub Unit
  𝒜 : (Fun K).Sub Unit
  b : Q.P → K.Sub Unit
  δ : ℝ
  T : Set Site
  countable : T.Countable
  subset : M.sites ⊆ T
  on_R : On (T \ M.sites) R
  on_B : On (T \ M.sites) B
  on_b (z) : On (T \ M.sites) (b z)
  on_J : On T J
  iso : GraphIso R ⊥ N ⊥ N'
  values : Q.Values Q.w 𝒜 b
  takes : M.Takes J B δ

namespace Factor
variable (O : Factor M Q)

def product : Product K.Res Q.P where
  F := M.sites
  T := O.T
  countable := O.countable
  subset := O.subset
  W := red M.source
  J := red (O.R.relImage (M.basis.relImage O.J))
  N := red O.N'
  A z := red (O.R.relImage (O.b z))
  on_W := red.on (M.iso.target ▸ Class.map _ M.on_basis)
  on_J := red.on (by sites [O.on_R, O.on_J, M.on_basis, O.subset])
  on_N := red.on (O.iso.target ▸ Class.map _ O.on_R)
  on_A z := red.on (Class.relImage _ O.on_R (O.on_b z))

def gap : ℝ := dist (Fun.const K O.N ⊓ O.𝒜) (Fun.const K O.N ⊓ fnOver S f O.B)

theorem abs_sub_le : |exc (Fun.const K O.N) (fnOver S f O.B) - exc (Fun.const K O.N) O.𝒜| ≤ O.gap := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_sub_sub_cancel_left]; exact abs_rk_sub_le ..

theorem mean_dist_le {b} (v : Q.Values Q.w (fnOver S f O.B) b) : (Q.w fun z => dist (O.product.A z) (red (O.R.relImage (b z)))) ≤ O.gap := by
  rw [gap, ← Q.generic.mean_dist ((Q.values_const _ _).inf O.values) ((Q.values_const _ _).inf v)]
  refine Q.w.mono fun z => (red.dist_le ..).trans ?_
  rw [← O.iso.dist_relImage ⟨bot_le, inf_le_left⟩ ⟨bot_le, inf_le_left⟩, relImage_source_inf O.iso, relImage_source_inf O.iso]

theorem full (h : M.HasDim Q s Λ m ε) (l : Λ ≤ Λ') (p : 0 ≤ Λ') (u : MeasurableSet U) :
    O.product.Full (Q.above U) (exc (Fun.const K O.N) O.𝒜) ((Q.plain s).map red) ((1 / 2) ^ s.card)
      (Y.unit * (exc (Fun.const K O.N) (fnOver S f O.B) * ((∫ x in U, m x) - ε) - Λ' * (O.δ + 3 * O.gap))) (Y.unit * Λ') := by
  refine fun X => Product.good_of_exists ?_
  rintro G (lG : G ≤ red O.N') (oG : On M.sitesᶜ G) rfl T t
  obtain ⟨E, i, ce, oG⟩ := On.exists_countable oG
  obtain ⟨V, A, v, d, oA, e, h⟩ := exists_fills h ((O.countable.union ce).union t)
  have := O.subset; have := O.on_R; have := O.on_B; have := O.on_J; have := M.subset; have := Y.pos
  have ev := Q.evaluates_plain Q.w s
  rw [← e, sysOver_sys, ← fnEmb_apply, Lax.map_top, ← (Fun.const K).map_top] at ev
  obtain ⟨a', _, va', ea, oa'⟩ : ∃ a, HasLim a ∧ Q.Values Q.w (fnOver S f A) a ∧ sampledSystem₂ ⊤ a = Q.plain s ∧ ∀ z, On (O.T ∪ T)ᶜ (a z) := by
    obtain ⟨a, _, va, ea⟩ := Sample.evaluates_iff.1 ev
    obtain ⟨W, w, -, oa⟩ := exists_common_sites ⊤ a
    obtain ⟨g, fix, d⟩ := exists_perm_disjoint v w (O.countable.union t) (by sites)
    exact ⟨_, .of_on (w.image g) fun z => On.image (oa z) g, On.fixed (X := fnOver S f A) ((fnEmb S f).on oA) fix ▸ va.copy g,
      by rw [← ea, ← sampled_perm g ⊤ a, Lax.map_top], fun z => On.compl (On.image (oa z) g) d⟩
  obtain ⟨a, _, va, oa⟩ := Q.generic.exists_values_on (fnOver_mem S f A) ((fnEmb S f).on oA)
  obtain ⟨b, _, vb, ob⟩ := Q.generic.exists_values_on (fnOver_mem S f O.B) ((fnEmb S f).on O.on_B)
  have ra (z) : rk (a' z) = 1 - (1 / 2) ^ s.card := by rw [← Q.rank_plain (z := z), ← ea]; simp [exc]
  have rA : rk A = 1 - (1 / 2) ^ s.card := by simpa [ra] using ((Q.generic.mean_rk va').trans ((fnEmb S f).rk_eq A)).symm
  refine ⟨fun z => red (a' z), inferInstance, fun z => red.on (by sites [oa' z]), by simp [← ea, Samp.map_sampled], fun D lD oD => ?_⟩
  have k := h U O.N O.N' O.J O.R O.B a b G D _ (O.T \ M.sites ∪ E) u ((O.countable.mono Set.sdiff_subset).union ce) (by sites) (by sites) (by sites)
    (fun z => by sites [oa z]) (fun z => On.inl (ob z)) (by sites) oD O.iso va vb lG lD
    (sup_comm O.B A ▸ M.mul_top O.takes (by sites) (by sites) (by sites) oA)
  have le {φ : Q.P → ℝ} (p : ∀ z, 0 ≤ φ z) (b : Bdd φ) : Q.above U φ ≤ Q.w φ := Weight.apply_le (Q.w.restrict_le _) p b
  have near := (le (fun _ => dist_nonneg) (by fun_prop)).trans (O.mean_dist_le vb)
  have same := (le (fun _ => dist_nonneg) (by fun_prop)).trans (Q.generic.mean_dist va' va).le
  have a₁ := (Q.above U).mono (f := fun z => exc G (O.product.A z))
    (g := fun z => exc G (red (O.R.relImage (b z))) + dist (O.product.A z) (red (O.R.relImage (b z)))) fun z => by
    grw [dist_comm, ← excess_le_dist₂]; exact excess_triangle₄ ..
  have a₂ := (Q.above U).mono (f := fun z => exc D (red (a z) ⊔ red (O.R.relImage (b z))))
    (g := fun z => exc D (O.product.A z ⊔ red (a' z)) + (dist (O.product.A z) (red (O.R.relImage (b z))) * (1 / 2) ^ s.card + dist (a' z) (a z))) fun z => by
    have x := excess_sup_pow₂ (On.indep (O.product.on_A z) (red.on (oa' z)) (by dsimp only [product]; sites))
      (On.indep (red.on (Class.relImage _ O.on_R (ob z))) (red.on (oa' z)) (by sites))
    simp only [pow_unit, red.rk_eq, ra, sub_sub_cancel] at x
    grw [← excess_le_dist₂, ← excess_le_dist₂, ← x, ← red.excess_spec_le (a' z), ← excess_sup_right_le _ (red (a z)) (red (O.R.relImage (b z))), sup_comm (red (a' z)),
      ← excess_triangle₄, ← excess_triangle₄]
  have a₃ := (Q.above U).mono (f := fun z => exc G (red (O.R.relImage (b z)))) (g := fun z => exc O.N (b z)) fun z => by
    grw [lG, red.excess_spec_le, ← O.iso.excess_relImage le_rfl bot_le, O.iso.relImage_source]
  have a₄ := (((Sample.evaluates_sys vb O.N).hasRank Q.generic).restrict (Q.plane ⁻¹' U)).mean_eq
  have a₅ := (Q.above U).nonneg (f := fun z => exc D (red (a z) ⊔ red (O.R.relImage (b z)))) (by simp)
  have a₆ := mul_le_mul (le_of_abs_le O.abs_sub_le) (show (Q.above U).mass ≤ 1 by simp) (Weight.mass_nonneg _) dist_nonneg
  have a₇ := M.nonneg O.takes
  simp only [Weight.map_add, Weight.map_sub, Weight.mul_const, Weight.const, dist_self, Samp.mean_rank_sampled, Sys.rank_sys, Weight.share, rA, sub_sub_cancel] at *
  obtain ⟨c, c0, rfl⟩ := exists_nonneg_add_of_le l
  have v0 : (0 : ℝ) ≤ (1 / 2) ^ s.card := by positivity
  generalize ((1 / 2) ^ s.card : ℝ) = v at *
  dsimp only [product, Quadrics.above] at *
  linear_combination k + Y.unit * ((Λ + c) * (v * (a₁ + a₆ + 2 * near) + a₂ + same) + c * (v * (a₃ + a₄ + a₇) + a₅))

end RankTwoForms.Descent.Newton.Factor
