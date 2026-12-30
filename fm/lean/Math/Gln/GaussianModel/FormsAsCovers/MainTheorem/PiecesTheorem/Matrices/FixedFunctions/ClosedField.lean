import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.MirroredFunctions

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Exchange
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model

variable {K F : Type} [OpField K] [OpField F] [Consts K F] (S : Exchange K F) (Z : Set Site) {J : Site ↪ Site} {x : F}

def exact : Subring (Up F) :=
  have one : Lies Zᶜ (1 : Up F) ∧ ∀ ε > 0, S.Agrees ε 1 1 := ⟨.of_fixed smul_one, fun _ p => (Agrees.of_poly .one (by simp)).mono p.le⟩
  { AddSubgroup.ofSub {x | Lies Zᶜ x ∧ ∀ ε > 0, S.Agrees ε x x} ⟨1, one⟩ fun x a y b => sub_eq_add_neg x y ▸
      ⟨(lying _ _).sub_mem a.1 b.1, fun ε p => add_halves ε ▸ (a.2 _ (half_pos p)).sub (b.2 _ (half_pos p))⟩ with
    one_mem' := one
    mul_mem' a b := ⟨(lying _ _).mul_mem a.1 b.1, fun ε p => add_halves ε ▸ (a.2 _ (half_pos p)).mul (b.2 _ (half_pos p))⟩ }

def _root_.FormsAsCovers.Summit.Prime.Yoneda.still (J : Site ↪ Site) : F →+* Up F := (mk₃.comp (Pi.constRingHom ..)).comp (moveHom J)

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.still_apply (J) (x : F) : still J x = mk₃ fun _ => move J x := rfl

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.norm_still (J) (x : F) : ‖still J x‖ = ‖x‖ :=
  let ⟨g, e⟩ := exists_move_eq J x; (tendsto_nhds_unique (tendsto_mk₃ fun _ => move J x) tendsto_const_nhds).trans (e ▸ rank_smul g x)

variable {Z} in
theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.lies_off {X : Type} [MulAction 𝔖 X] [Nominal X] (d : Disjoint (.range J) Z) (x : X) : Lies Zᶜ (move J x) :=
  (lies_move J (Nominal.lies x)).mono (Set.image_univ.trans_le d.subset_compl_right)

def fixedElements : Subring F := ⨅ J : {J : Site ↪ Site // Disjoint (.range J) Z}, (S.exact Z).topologicalClosure.comap (still J)

variable {S Z}

theorem mem_fixedElements : x ∈ S.fixedElements Z ↔ ∀ J : Site ↪ Site, Disjoint (.range J) Z → ∀ ε > 0, ∃ y ∈ S.exact Z, ‖still J x - y‖ < ε := by
  simp only [fixedElements, Subring.mem_iInf, Subtype.forall, ← dist_eq_norm]; exact forall₂_congr fun _ _ => Metric.mem_closure_iff

theorem isClosed_fixedElements : IsClosed (S.fixedElements Z : Set F) := by
  rw [fixedElements, Subring.coe_iInf]; exact isClosed_iInter fun J => isClosed_closure.preimage (AddMonoidHomClass.isometry_of_norm _ (norm_still J)).continuous

theorem smul_mem_fixedElements (g : 𝔖) (m : x ∈ S.fixedElements Z) : g • x ∈ S.fixedElements Z := mem_fixedElements.2 fun J d => by
  obtain ⟨T, c, o⟩ := exists_lies x
  obtain ⟨k, e⟩ := Site.exists_extend (c.image g) J.injective.injOn
  rw [still_apply, move_eq J (o.image g) e, ← mul_smul, ← move_eq (g.toEmbedding.trans J) o fun t m => e _ ⟨t, m, rfl⟩]
  exact mem_fixedElements.1 m _ (d.mono_left (Set.range_comp_subset_range g J))

theorem const_spec (sub : S.A ∪ S.B ⊆ Z) (d : Disjoint (.range J) Z) {c : Up K} (o : Lies Zᶜ c) :
    S.IsPoly 0 (emb _ (Up F) c) ∧ ∀ v, ∀ a ∈ S.O v, S.Θ (emb _ (Up F) c • a) = emb _ (Up F) c • S.Θ a := by
  obtain ⟨c, on, rfl⟩ := exists_rep d.subset_compl_right o
  replace o (q) := (on.apply q).mono (Set.compl_subset_compl.2 sub)
  exact ⟨S.isPoly_const fun q => (o q).mono (by simp), fun _ _ m => Θ_eq ((S.Θ_spec m).1.const o)⟩

theorem const_exact (sub : S.A ∪ S.B ⊆ Z) (d : Disjoint (.range J) Z) {c : Up K} (o : Lies Zᶜ c) : emb _ _ c ∈ S.exact Z :=
  ⟨(emb _ (Up F)).lies_iff.2 o, fun _ p => ((const_spec sub d o).elim Agrees.of_poly).mono p.le⟩

theorem const_mem_fixedElements (sub : S.A ∪ S.B ⊆ Z) (c : K) : emb K F c ∈ S.fixedElements Z := mem_fixedElements.2 fun J d _ p =>
  ⟨_, const_exact sub d (lies_mk₃ fun _ => lies_off d c), by rwa [emb_mk₃, still_apply, map_move J (emb K F) (emb K F).map_smul', sub_self, norm_zero]⟩

theorem inv_mem_fixedElements [Serves K F] (sub : S.A ∪ S.B ⊆ Z) {x : Fˣ} (m : x.1 ∈ S.fixedElements Z) : x⁻¹.1 ∈ S.fixedElements Z := mem_fixedElements.2 fun J d ε p => by
  obtain ⟨y, m, near⟩ := mem_fixedElements.1 m J d _ (half_pos p)
  obtain ⟨⟨c, small, u⟩, T, le, count, on⟩ := And.intro (exists_isUnit_add (K := Up K) y) m.1.exists_countable
  obtain ⟨g, fix, off⟩ := Free.exists_into count (Nominal.lies c) J
  obtain ⟨u, e⟩ := u.map (MulSemiringAction.toRingHom 𝔖 _ g)
  rw [MulSemiringAction.toRingHom_apply, smul_add, on.fixed fix, smul_emb] at e
  have k : u.1 ∈ S.exact Z := e ▸ add_mem m (const_exact sub d (off.mono (Set.union_subset (Set.inter_subset_left.trans le) d.subset_compl_right)))
  refine ⟨u⁻¹.1, ⟨k.1.of fun g e => u.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul', u.mul_inv, smul_one]), (k.2 · · |>.inv)⟩, ?_⟩
  have unit := x.isUnit.map (still J)
  rw [← rank_unit_mul unit, ← rank_mul_unit u.isUnit, mul_sub, ← map_mul, x.mul_inv, map_one, one_sub_mul, u.inv_mul_cancel_right, e, add_sub_right_comm]
  grw [norm_add_le, OpHom.rank_map, rank_smul, norm_sub_rev]
  linarith [norm_sub_norm_le (still J x.1) y, isUnit_iff_rank.1 unit]

end FormsAsCovers.Summit.Prime.Yoneda.Exchange
