import Gln.GaussianModel.Varieties.Pascal.Action
import Gln.GaussianModel.Varieties.Pascal.FormulaRanks
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.ClosedFields
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Filter Topology GaussianCohomology Setting Ground Real
open Maass (ulim udiag FieldUltrapower)

variable [Ground] {α β J C Λ ι : Type} [Fintype α] [Fintype β] [Finite J] [Fintype Λ] [DecidableEq Λ] [Finite ι] {ε b : ℝ}

theorem formRank_of_models {Ω : Lin} [Tensor Ω] (σ : PartialFieldEmb Kbar Ω) (A : Matrix α β (J ⊕ C)) (l) (y : C → F) {ξ} {m : J × Bool → Mark} {B}
    (h : ∀ ⦃ε M⦄, IsModel ε ξ m M → Alike ε (σ <| M ·) B) : formRank A l B (σ <| graphIn <| y ·) = formRank A l (line matrices ξ <| m ·) (graphIn <| y ·) := by
  refine formRank_map A l _ _ σ (fun _ => graphIn_mem _) fun K k => eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos pos) (Nat.card ((α × β) × J × Bool))
  obtain ⟨M, model⟩ := exists_isModel ξ m d
  have a := ((h model).comp Prod.snd).dist_meet (l ·.2.1) (σ K)
  rw [meet_map σ (fun _ => field_le (model.1 _)) k] at a
  exact (dist_triangle_left ..).trans ((add_le_add a ((model.alike_self.comp Prod.snd).dist_meet _ K)).trans (by linarith))

def scale : Ultrafilter ℕ := τ.𝒰.map τ.N

instance : Unbounded (scale : Filter ℕ) := ⟨id, τ.tendsto_N⟩

theorem tendsto_unit : Tendsto (max · 1) (scale : Filter ℕ) atTop := tendsto_atTop_mono (le_max_left · 1) τ.tendsto_N

def limitLine (b : ℝ) (m : Mark) : (FieldUltrapower scale L).Sub Unit := ulim scale fun i => finiteLine matrices ⌈b * (max i 1 : ℕ)⌉₊ m

theorem sameType_limit : SameType ((udiag scale L).toPartialFieldEmb (constants L)) (lines matrices) fun m => leg (site m.1) (limitLine (exp m.1) m.2) := fun α _ l m K k => by
  have := (tendsto_finiteLine matrices (fun a => part (l a) (site (m a).1)) scaleOf (m · |>.2) k).comp (tendsto_natCast_atTop_atTop.comp tendsto_unit)
  simp only [scaleOf_part, Function.comp_def] at this; simp only [limitLine, lines, meet_leg]
  exact tendsto_nhds_unique (tendsto_meet_ultralimit scale _ _ fun _ => K) this

theorem isGaloisExt_field : IsGaloisExt (field matrices) Kbar := by
  have e (N : SubField L) : N.image (.id L) = N := by ext; simp
  exact (((Theory.out L).isClosure_iff (F := field matrices) (rich Θ.constants_le)
    ⟨theta_le, L, _, inferInstance, .id L, Kbar, by rw [e, e]; exact ⟨isClosure.1, field_le⟩⟩).2 isClosure).1

theorem exists_limit : ∃ Γ : PartialFieldEmb Kbar (FieldUltrapower scale L), (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Kbar X → (constants L).upow scale (Γ X) ∧ (Neutral X → Γ X = udiag scale L X)) ∧
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃ε ξ M⦄ {m : ι → Mark}, IsModel ε ξ m M → Alike ε (Γ <| M ·) (limitLine (exp ξ) <| m ·) := by
  obtain ⟨t⟩ := sameType_limit.nonempty
  have const n m : Neutral (finiteLine matrices n m) := by
    unfold finiteLine; split; exacts [Class.HasMap.preimage (neutral_packing ..) (Class.bot _), Class.bot _]
  have le : formulas ((constants L).upow scale) (fun m : ℝ × Mark => leg (site m.1) (limitLine (exp m.1) m.2)) ≤ ((constants L).upow scale).toClass :=
    formulas_le (SubField.closed _) (by simp) fun _ _ => by simp only [along_mem, limitLine]; exact SubField.uprod_ultralimit (.of_forall fun _ => const _ _)
  obtain ⟨Γ, mem, e⟩ := ((isClosure_constants L).isClosure_ultrapower (rich le_rfl) scale).embeds isGaloisExt_field (rich le_invariants) t.inv <| by
    rintro _ _ _ ⟨X, x, rfl⟩
    exact along_mem.1 (le (invariants_apply.1 (t.inv_mem (fun _ _ _ => SubField.subfieldUltrapower_udiag_iff.2) Set.mem_range_self x)))
  refine ⟨Γ, fun _ _ _ x => ⟨(mem x).2, fun n => (e (le_invariants n)).trans (t.inv_const n)⟩, fun _ _ _ _ _ _ h => ?_⟩
  simpa only [e (h.1 _), Alike.along_right] using h.alike t

@[irreducible] def toLimit : PartialFieldEmb Kbar (FieldUltrapower scale L) := exists_limit.choose

theorem IsModel.alike_limit {M} {m : ι → Mark} (h : IsModel ε (log b) m M) (pos : 0 < b) : Alike ε (toLimit <| M ·) (limitLine b <| m ·) := by
  simpa only [toLimit, exp_log pos] using exists_limit.choose_spec.2 h

def graphOf (x : UltraPower R scale) : (FieldUltrapower scale L).Sub (Unit ⊕ Unit) := ulim scale fun i => graphIn (Function.invFun (ultraMk Qbar R scale) x i)

theorem mk_eq_mk {x y : ℕ → R} : UltraPower.mk scale x = .mk scale y ↔ ulim scale (graphIn <| x ·) = ulim scale (graphIn <| y ·) := by
  have e (a b : R) : dist (graphIn a) (graphIn b) = 2 * ‖a - b‖ := (Emb.dist_eq ..).trans Op.dist_graph
  have := tendsto_nhds_unique ((Maass.tendsto_dist_ultralimit scale (graphIn <| x ·) (graphIn <| y ·)).congr fun _ => e ..) ((UltraPower.tendsto_rank scale (x - y)).const_mul 2)
  rw [← dist_eq_zero (x := ulim ..), this]; simp [sub_eq_zero]

theorem graphOf_mk (x : ℕ → R) : graphOf (.mk scale x) = ulim scale (graphIn <| x ·) := mk_eq_mk.1 (Function.invFun_eq (f := ultraMk Qbar R scale) ⟨x, rfl⟩)

theorem graphOf_smul (g : Equiv.Perm Site) (x) : graphOf (g • x) = perm g (graphOf x) := by
  obtain ⟨x, rfl⟩ := UltraPower.mk_surjective scale x
  have e (a : R) : graphIn (g • a) = perm g (graphIn a) := (congrArg _ (Op.graph_smul g)).trans (SitedFieldEmbedding.map_perm ..)
  simp [UltraPower.smul_mk, graphOf_mk, e]

theorem exists_emb : ∃ γ : F →ₒ[Qbar] UltraPower R scale, γ.comp const = toUltraPower Qbar R scale ∧ ∀ x, graphOf (γ x) = toLimit (graphIn x) := by
  have spec (x : F) := exists_limit.choose_spec.1 (graphIn_mem x)
  rw [← toLimit.eq_1] at spec
  have (x : F) : ∃ y, graphOf y = toLimit (graphIn x) := by
    have total := Op.exists_graph.1 ⟨_, Op.graph_map toLimit.toSitedFieldEmbedding.toHom (Mirror.of.symm x)⟩
    have e := (Lin.Map.graph_ofGraph (toLimit (graphIn x)) total.1 total.2).symm
    obtain ⟨f, _, mem, lim⟩ := Maass.exists_ultralimitMap (fun _ => rich (le_refl (constants L))) (e ▸ (spec x).1)
    choose y h using fun i => (range_graph_iff (constants L).incl (y := Mirror.of.symm (toMap.symm (f i)))).1 (by simpa [← graph_toMap] using mem i)
    refine ⟨.mk _ (Mirror.of <| y ·), ?_⟩
    rw [graphOf_mk, e, ← lim, ← Maass.ultralimit_graph]; congr; ext1 i
    exact (graph_ofFEmb ..).symm.trans (by simp [h, ← graph_toMap])
  choose f h using this
  have inj {x y} (e : graphOf x = graphOf y) : x = y := by
    obtain ⟨x, rfl⟩ := UltraPower.mk_surjective scale x; obtain ⟨y, rfl⟩ := UltraPower.mk_surjective scale y
    rwa [graphOf_mk, graphOf_mk, ← mk_eq_mk] at e
  have c x : f (const x) = toUltraPower Qbar R scale x := inj <| by
    rw [h, (spec _).2 (graphIn_const x ▸ graphIn_mem x), graphIn_const]; exact (graphOf_mk fun _ => x).symm
  have ring k x y : f (cond k (x + y) (x * y)) = cond k (f x + f y) (f x * f y) := inj <| by
    obtain ⟨u, p⟩ := UltraPower.mk_surjective scale (f x); obtain ⟨w, q⟩ := UltraPower.mk_surjective scale (f y)
    have a := (h x).symm; have b := (h y).symm
    rw [← p, graphOf_mk] at a; rw [← q, graphOf_mk] at b; rw [h, ← p, ← q, ← map_add, ← map_mul]
    simp only [graphIn, ← PartialFieldEmb.toFEmb_apply] at a b ⊢; generalize toLimit.toSitedFieldEmbedding = σ at a b
    cases k <;> simp only [cond, graphOf_mk] <;> simp [graphIn, Op.graph_mul, Op.graph_add, Lin.Sub.relComp, Lin.Sub.relSymm, Lin.Sub.relProd, Lin.Sub.relOfMat, a, b]
  let φ : F →+* UltraPower R scale := .mk' ⟨⟨f, by simpa using c 1⟩, ring false⟩ (ring true)
  refine ⟨⟨⟨φ, fun g x => inj ?_, fun _ => Neumann.norm_map φ _⟩, fun r => (c (algebraMap _ _ r)).trans (AlgHomClass.commutes ..)⟩, DFunLike.ext _ _ c, h⟩
  rw [graphOf_smul]; exact (h _).trans (by rw [graphIn_smul, toLimit.map_perm g (graphIn_mem x), ← h]; rfl)

abbrev germsOf : Germs F R := ⟨scale, (max · 1), by simp, tendsto_unit, exists_emb.choose, const, exists_emb.choose_spec.1⟩

theorem graphOf_emb (x) : graphOf (germsOf.emb x) = toLimit (graphIn x) := exists_emb.choose_spec.2 x

variable (A : Matrix α β (J ⊕ C)) (s : J → Λ × Qbar × ℝ)

theorem lineRank_all (y : C → UltraPower R scale) (pos : 0 < b) :
    germsOf.all.lineRank b (A.map (Sum.map s y)) = formRank A (fun j => name (s j).1) (limitLine b <| markOf s ·) (graphOf <| y ·) := by
  refine ((tendsto_formRank A _ scale _ _).congr fun i => (mrank_stage A s _ (by positivity)).symm.trans ?_).limUnder_eq
  congr 2; ext p q; simp only [Matrix.of_apply, Matrix.map_apply]; cases A p.1 q.1 <;> rfl

theorem lineRank_eq (y : C → F) (pos : 0 < b) :
    germsOf.lineRank b (A.map (Sum.map s y)) = formRank A (fun j => name (s j).1) (line matrices (log b) <| markOf s ·) (graphIn <| y ·) := by
  rw [← formRank_of_models toLimit A _ y fun _ _ h => h.alike_limit pos, ← funext fun c => graphOf_emb (y c), ← lineRank_all A s _ pos]
  unfold Germs.lineRank; congr! 4 with i; ext p q; simp only [Matrix.map_apply, Matrix.of_apply]; cases A p.1 q.1 <;> rfl

theorem movesLine_germsOf (z : Z) : germsOf.MovesLine (galOf z) (modulus z) (actOp z) := by
  refine ⟨modulus_pos z, fun A b pos => ?_⟩
  obtain ⟨J, _, s, A, rfl⟩ := exists_finite A
  rw [Matrix.map_map, Sum.map_comp_map, lineRank_eq _ _ _ pos, lineRank_eq _ _ _ (mul_pos (modulus_pos z) pos)]
  simp only [Function.comp_apply, graphIn_actOp]
  refine formRank_of_models (act z) A _ id fun ε M h => ?_
  convert Alike.along_right (e := part (site (log b + z.1.toAdd))) |>.1 (h.alike (carry matrices z.1.toAdd (galOf z))) using 2 with j j
  · exact act_eq z (h.1 j)
  rw [log_mul (modulus_pos z).ne' pos.ne', modulus_apply, log_exp, add_comm]; obtain ⟨_, _ | _⟩ := j <;> rfl

omit [Ground] in
theorem Alike.dist_inter {Ω : Lin} [Tensor Ω] {A B : ι → Ω.Sub Unit} (h : Alike ε A B) : dist (rk (Lin.Sub.inter A)) (rk (Lin.Sub.inter B)) ≤ Nat.card ι * ε := by
  have e (A : ι → Ω.Sub Unit) : Lin.Sub.inter A = ⊤ ⊓ (Sheaf.box A).comap (.pull fun _ => ()) := by ext; simp
  have k {A B : ι → Ω.Sub Unit} (h : Below ε A B) := h.apply (K := ⊤) (·) (.pull fun _ => ()) (by simp) (by simp)
  rw [e, e]; exact abs_le.2 ⟨by linarith [k h.2], by linarith [k h.1]⟩

theorem IsModel.exists_idem {ξ M} (h : IsModel ε ξ (markOf s) M) (j) : ∃ y : F, dist (graphIn y) (idem (M (j, false)) (M (j, true))) ≤ 10 * ε := by
  have mem k := field_le (h.1 k)
  obtain ⟨f, m, near⟩ := (rich constants_le).exists_map_near_rel (R := idem (M (j, false)) (M (j, true))) (Class.inf _ (Class.comap _ (mem _)) (Class.comap _ (mem _)))
  obtain ⟨y, e⟩ := (range_graph_iff Kbar.incl (y := Mirror.of.symm (toMap.symm f))).1 (by simpa [← graph_toMap] using m)
  refine ⟨Mirror.of y, ?_⟩
  rw [show graphIn (Mirror.of y) = f.graph from (graph_ofFEmb ..).symm.trans (by simp [e, ← graph_toMap]), dist_eq_two_mul_excess, f.rk_graph]
  have one (X : L.Sub Unit) : Lin.Sub.inter (fun _ : Unit => X) = X := by ext; simp
  have two (X : Bool → L.Sub Unit) : Lin.Sub.inter X = X false ⊓ X true := by ext; simp
  have a k := abs_le.1 (h.alike_self.comp fun _ : Unit => (j, k)).dist_inter; have b := (abs_le.1 (h.alike_self.comp (j, ·)).dist_inter).2
  have zero : rk (line matrices ξ (markOf s (j, false)) ⊓ line matrices ξ (markOf s (j, true))) ≤ 0 := by
    simp only [line, markOf, ← step_clamp_eq_step _ _ (s j).2.2]
    exact (rk_mono (inf_le_inf_left _ inf_le_right)).trans_eq ((RankTwoForms.Planes.Acts.rk_kernel _ (.adm _) (clamp_mem _).1 le_rfl (by simpa using (clamp_mem _).2)).trans (sub_self _))
  simp only [one, two] at a b; simp only [line, rk_step, Bool.forall_bool, markOf, cond, Option.elim] at a
  generalize M (j, false) = X, M (j, true) = Y at a b near ⊢
  have size : rk (idem X Y) ≤ rk X + rk Y := by grw [idem_eq, rk_map_le, rk_prod]
  rw [show (idem X Y).map .fst = X ⊔ Y by rw [idem_eq, Lin.Sub.sup_eq_map]; ext; simp [Pi.add_def], excess_of_ge₂ le_top] at near
  simp only [rk_top, Nat.card_eq_fintype_card, Fintype.card_unit, Fintype.card_bool, Nat.cast_one, Nat.cast_ofNat] at a b near ⊢
  linarith [rk_sup_add_inf X Y, a.1.1, a.1.2, a.2.1, a.2.2]

theorem mrank_germs (A : Matrix α β (UltraPower R scale)) : mrank A = relRank fun p q => graphOf (A p q) := by
  choose x e using fun p q => UltraPower.mk_surjective scale (A p q)
  obtain rfl : A = .of fun p q => .mk scale (x p q) := Matrix.ext (e · · |>.symm)
  simp only [Matrix.of_apply, graphOf_mk]
  refine tendsto_nhds_unique ((GaussianCohomology.tendsto_mrank scale (UltraPower.mk scale) (UltraPower.tendsto_rank scale) fun i => .of (x · · i)).congr fun i => ?_) (tendsto_relRank scale _)
  rw [← mrank_map _ (toOps.comp const), mrank_eq_relRank]; simp

theorem IsModel.exists_leg {ξ M} (model : IsModel ε ξ (markOf s) M) (j) (k : Site) : ∃ y : F, On (.range (part k)) (graphOf (germsOf.emb y)) ∧
    dist (graphOf (germsOf.emb y)) (idem (leg k (toLimit (M (j, false)))) (leg k (toLimit (M (j, true))))) ≤ 10 * ε := by
  obtain ⟨y, h⟩ := model.exists_idem s j; obtain ⟨ρ, copy⟩ := exists_copy (part k)
  have a := field_le (model.1 (j, false)); have b := field_le (model.1 (j, true))
  refine ⟨ρ y, ?_⟩
  rw [graphOf_emb, copy, map_along (f := (toLimit ·)) (toLimit.map_perm · (graphIn_mem y))]
  rw [idem, ← toLimit.dist_eq (graphIn_mem y) (Kbar.inf (Kbar.comap a) (Kbar.comap b)), toLimit.map_inf (Kbar.comap a) (Kbar.comap b),
    toLimit.map_comap _ a, toLimit.map_comap _ b] at h
  exact ⟨on_along, by simpa only [idem, ← Hom.map_comap, ← Hom.map_inf, Emb.dist_eq]⟩

theorem hasLine_germsOf : germsOf.HasLine := by
  refine ⟨fun {Λ J} _ _ _ α β _ _ s b ε pos e => ?_⟩
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e ((2 * Nat.card ((α × β) × J × Bool) + 3 * Nat.card (α × β)) * 10)
  obtain ⟨M, model⟩ := exists_isModel (log b) (markOf s) d
  choose y lies near using fun j => model.exists_leg s j (name (s j).1)
  refine ⟨y, fun A apart => ?_⟩
  have k {S x} : Lies S x → On S (graphOf x) := .imp fun _ => .imp_right (.imp_right fun h g f => (graphOf_smul g x).symm.trans (congrArg _ (h g f)))
  have := dist_formRank A (fun j => name (s j).1) _ graphOf (by positivity) ((model.alike_limit pos).mono (by linarith)) lies near
    fun p q c j e => let ⟨S, a, b⟩ := apart p q c j e; ⟨S, k (a.of fun g e => (germsOf.emb.map_smul' g _).symm.trans (congrArg _ e)), k b⟩
  rw [lineRank_all A s id pos, mrank_germs, show (fun p q => graphOf (A.map (Sum.elim (germsOf.emb <| y ·) id) p q)) = fun p q => (A p q).elim (graphOf <| germsOf.emb <| y ·) graphOf by
    ext p q : 2; rw [Matrix.map_apply]; cases A p q <;> rfl]
  exact this.trans (by linarith)

end GaussianVarieties.Pascal
