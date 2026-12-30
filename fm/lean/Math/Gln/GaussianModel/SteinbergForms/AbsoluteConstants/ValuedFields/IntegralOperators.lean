import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.OperatorRings
import Gln.GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.ExactMaps
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField

noncomputable section
namespace SteinbergForms.Absolute.Valued
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lin.Sub Filter Topology
open GaussianFoundations.Laurent (Op Sym)
open Maass.Reduction (Onto)
open Maass.Reduction.ValuationRanks.Valuations (pol poles HasValue pol_comp pol_add pol_eq rk_poles exists_value)
open SteinbergRankThree.Bundles.DeFinettiTheory (toMap mem_graph)
variable {F Ω N : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem toMap_one : toMap (1 : Op F) = 1 := by ext; simp
theorem toMap_zero : toMap (0 : Op F) = 0 := by ext; simp
theorem toMap_mul (a b : Op F) : toMap (a * b) = (toMap a).comp (toMap b) := by ext; simp
theorem toMap_add (a b : Op F) : toMap (a + b) = toMap a + toMap b := by ext; simp

theorem exists_toMap (a : F.Map Unit Unit) : ∃ b, toMap b = a :=
  (Op.exists_graph.2 ⟨a.graph_total, a.graph_functional⟩).imp fun _ h => Lin.Map.graph_injective h

theorem exists_opHom {A : Subring (Op F)} (β : A →+* Op N) : ∃ φ : OpHom F N, ∀ a : A, φ.Rel (toMap a.1) (toMap (β a)) := by
  classical
  let _ (ι : Type) [Finite ι] := Fintype.ofFinite ι
  let p {N : Lin} (β : A →+* Op N) {ι κ : Type} [Finite ι] [Finite κ] (M : κ → ι → A) (b : N.Map ι κ) := ∀ v k, b v k = ∑ i, β (M k i) (v i)
  have mat {N : Lin} (β : A →+* Op N) {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) : p β (f.row · ·) (.ofMat f) := fun v k => by
    simp [GaussianFoundations.Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have comp {N : Lin} {β : A →+* Op N} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {M M'} {b : N.Map κ μ} {a : N.Map ι κ} (h : p β M b) (h' : p β M' a) :
      p β (fun m i => ∑ k, M m k * M' k i) (b.comp a) := fun v k => by simpa [h _ _, h' _ _] using Finset.sum_comm
  refine ⟨⟨fun a b => ∃ M, p A.subtype M a ∧ p β M b, fun {_ _ _ _ _ b c} ⟨M, h, k⟩ ⟨M', h', k'⟩ => ?_, fun f => ⟨_, mat _ f, mat _ f⟩,
    fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, comp h h', comp k k'⟩, fun ⟨M, h, k⟩ ⟨M', h', k'⟩ => ⟨Sum.elim M M', fun v => by simp [h v, h' v], fun v => by simp [k v, k' v]⟩⟩,
    fun a => ⟨fun _ _ => a, by simp [p], by simp [p]⟩⟩
  obtain rfl : M = M' := by ext j i u; simpa [Pi.single_apply, apply_ite] using (h (Pi.single i u) j).symm.trans (h' _ j)
  ext; rw [k, k']

section
variable [Ranked F] [Ranked Ω] [Ranked N] {x : Spec F Ω}

variable (x) in
def integralOperators₄ : Subring (Op F) where
  carrier := {a | pol x (toMap a) ≤ 0}
  zero_mem' := by simp [toMap_zero]
  one_mem' := by simp [toMap_one]
  add_mem' {a b} h k := (toMap_add a b ▸ pol_add x _ _).trans (add_nonpos h k)
  mul_mem' {a b} h k := (toMap_mul a b ▸ pol_comp x _ _).trans (add_nonpos h k)
  neg_mem' {a} h := ((show toMap (-a) = (Lin.Map.ofMat (-1)).comp (toMap a) by ext; simp) ▸ pol_comp x _ _).trans (by simpa)

theorem mem_integralOperators {a : Op F} : a ∈ integralOperators₄ x ↔ (x a.graph).comap .inr = ⊥ := (rk_nonneg _).ge_iff_eq'.trans rk_eq_zero

theorem mem_integralOperators_iff_graph {a : Op F} : a ∈ integralOperators₄ x ↔ ∃ b : Op Ω, x a.graph = b.graph :=
  ⟨fun h => let ⟨b, h⟩ := exists_value h; let ⟨c, e⟩ := exists_toMap b; ⟨c, h.trans (congrArg Lin.Map.graph e.symm)⟩, fun ⟨b, e⟩ => mem_integralOperators.2 (by simp [e])⟩

theorem exists_values {A : Subring (Op F)} (l : A ≤ integralOperators₄ x) : ∃ β : A →+* Op Ω, ∀ a, x a.1.graph = (β a).graph := by
  choose b e using fun a : A => mem_integralOperators_iff_graph.1 (l a.2)
  have h a : HasValue x (toMap a.1) (toMap (b a)) := e a
  have u {a c} (h : HasValue x (toMap (a : A).1) (toMap c)) : b a = c := Op.graph_inj.1 ((e a).symm.trans h)
  exact ⟨.mk' ⟨⟨b, u HasValue.one.congr⟩, fun a c => u ((h a).comp (h c)).congr⟩ fun a c => u (((h a).add (h c)).congr (fun _ => rfl) fun _ => rfl), e⟩

theorem mem_of_integralOperators (P : OpRing F) (h : ∀ a ∈ integralOperators₄ x, P.Mem (toMap a)) {a : F.Map ι κ} (l : pol x a ≤ 0) : P.Mem a := by
  classical
  have := Fintype.ofFinite ι
  let m k i : F.Map Unit Unit := (Lin.Map.ofMat (.pull fun _ => k)).comp (a.comp (.ofMat (.of fun v j => if j = i then v () else 0)))
  have r k i : P.id.Rel (m k i) (m k i) := by
    obtain ⟨b, e⟩ := exists_toMap (m k i)
    exact ⟨e ▸ h b (show pol x _ ≤ 0 by grw [e, pol_comp, pol_comp, l]; simp), rfl⟩
  have e k u : (∑ i, (m k i).comp (.ofMat (.pull fun _ => i))) u () = a u k := by
    simp [m]; rw [← Finset.sum_apply, ← map_sum]; exact congrArg (a · k) (by ext; simp)
  exact (OpHom.Rel.of_rows (φ := P.id) fun k => ⟨_, _, .sum fun i => P.id.comp (r k i) (P.id.ofMat _), e k, e k⟩).1

theorem poleOrder_nonpos_of_integralOperators_le {y : Spec F N} (h : integralOperators₄ x ≤ integralOperators₄ y) {a : F.Map ι κ} (l : pol x a ≤ 0) : pol y a ≤ 0 :=
  let ⟨_, r⟩ := mem_of_integralOperators (OpHom.ofSpec y).domain (fun _ m => (exists_value (h m)).imp fun _ => OpHom.ofSpec_rel.2) l
  (HasValue.pol_eq (OpHom.ofSpec_rel.1 r)).le

variable (x) in
def HasBases : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (κ : Type) [Finite κ] (X : F.Sub ι), rk X ≤ Nat.card κ →
  ∃ (a : F.Map ι κ) (b : F.Map κ ι), pol x a ≤ 0 ∧ pol x b ≤ 0 ∧ (∀ v ∈ X, b (a v) = v) ∧ ∀ w, b w ∈ X

namespace HasBases
variable (h : HasBases x)
include h

theorem exists_proj (X : F.Sub ι) : ∃ e : F.Map ι ι, pol x e ≤ 0 ∧ (∀ v ∈ X, e v = v) ∧ ∀ w, e w ∈ X :=
  let ⟨a, b, p, q, f, m⟩ := h ι X (rk_le_card X)
  ⟨b.comp a, (pol_comp ..).trans (add_nonpos q p), f, fun _ => m _⟩

theorem exists_spec (β : integralOperators₄ x →+* Op N) : ∃ y : Spec F N, ∀ a, y a.1.graph = (β a).graph := by
  obtain ⟨φ, r⟩ := exists_opHom β
  have val {ι κ : Type} [Finite ι] [Finite κ] {a : F.Map ι κ} (l : pol x a ≤ 0) : φ.Rel a (φ.val a) :=
    let ⟨_, q⟩ := mem_of_integralOperators φ.domain (fun a m => ⟨_, r ⟨a, m⟩⟩) l; q.val_eq ▸ q
  have le {ι : Type} [Finite ι] {e : F.Map ι ι} {e'} (q : φ.Rel e e') : rk e'.range ≤ rk e.range := by
    have size {N : Lin} [Ranked N] (e : N.Map ι ι) (n) : rk (e.right (Fin n)).range = n * rk e.range := by
      rw [Lin.Map.range, show ⊤ = (⊤ : N.Sub ι).right (Fin n) by ext; simp, Lin.Map.image_right]; simp
    by_contra! d
    obtain ⟨n, l⟩ := exists_lt_nsmul (sub_pos.2 d) 1
    obtain ⟨a, b, p, p', f, -⟩ := h (Fin ⌈n * rk e.range⌉₊) (e.right (Fin n)).range (by simpa [size] using Nat.le_ceil _)
    have := φ.unique (q.right (μ := Fin n)) ((φ.comp (val p') (φ.comp (val p) q.right)).congr (fun u => f _ (Lin.Map.mem_image.2 ⟨u, trivial, rfl⟩)) fun _ => rfl)
    have : n * rk e'.range ≤ ⌈n * rk e.range⌉₊ := by grw [← size, this, Lin.Map.range, Lin.Map.image_comp, Lin.Map.rk_image_le, rk_le_card]; simp
    rw [nsmul_eq_mul] at l; linarith [Nat.ceil_lt_add_one (mul_nonneg n.cast_nonneg (rk_nonneg e.range))]
  choose e p f m using fun (ι : Type) [Finite ι] => h.exists_proj (ι := ι)
  have rank {ι : Type} [Finite ι] (X) : rk (φ.val (e ι X)).range = rk X := by
    have q := val (p ι X)
    have a : (e ι X).range = X := le_antisymm (Lin.Map.image_le_iff.2 fun _ _ => by simp [m]) fun v n => Lin.Map.mem_image.2 ⟨v, trivial, f _ _ _ n⟩
    have b : (1 - e ι X).range ≤ (e ι X).ker := Lin.Map.image_le_iff.2 fun _ _ => by simp [f, m]
    have c : (φ.val (e ι X)).ker ≤ (1 - φ.val (e ι X)).range := fun v n => Lin.Map.mem_image.2 ⟨v, trivial, by simpa using n⟩
    linarith [le q, le (OpHom.Rel.one.sub q), congrArg rk a, rk_mono b, rk_mono c, (e ι X).rk_ker_add_range, (φ.val (e ι X)).rk_ker_add_range]
  have lax {ι κ : Type} [Finite ι] [Finite κ] {a : F.Map ι κ} {b X Y} (q : φ.Rel a b) (l : X ≤ a.preimage Y) :
      (φ.val (e ι X)).range ≤ b.preimage (φ.val (e κ Y)).range := Lin.Map.image_le_iff.2 fun v _ => by
    have q := φ.comp q (val (p ι X))
    simpa using ⟨_, DFunLike.congr_fun (φ.unique ((φ.comp (val (p κ Y)) q).congr (fun u => f _ _ _ (Lin.Map.mem_preimage (f := a) |>.1 (l (m ι X u)))) fun _ => rfl) q) v⟩
  let y : Spec F N := ⟨⟨fun X => (φ.val (e _ X)).range, rk_eq_card.1 (by simp [rank]), rk_eq_zero.1 (by rw [rank, rk_bot]),
    fun {_ _ _ _ g X Y} l => by simpa using lax (X := X) (Y := Y) (φ.ofMat g) (by simpa)⟩, rank⟩
  refine ⟨y, fun a => eq_of_le_of_rk_le (fun v n => ?_) (by simp)⟩
  have : y a.1.graph ≤ Lin.Map.preimage _ (y ⊥) := lax ((φ.comp (r a) (φ.ofMat .fst)).sub (φ.ofMat .snd)) fun _ => by simp +contextual [mem_graph]
  simpa [mem_graph, sub_eq_zero, Laurent.unit_fun_eq] using this n

theorem ext {y z : Spec F N} (l : integralOperators₄ x ≤ integralOperators₄ y) (q : ∀ a ∈ integralOperators₄ x, z a.graph = y a.graph) (X : F.Sub ι) : y X = z X := by
  obtain ⟨e, p, f, m⟩ := h.exists_proj X
  obtain ⟨e', a, b⟩ := mem_of_integralOperators ⟨fun a => ∃ b, HasValue y a b ∧ HasValue z a b, fun f => ⟨_, .ofMat f, .ofMat f⟩,
    fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.comp c, b.comp d⟩, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.pair c, b.pair d⟩⟩
      (fun a m => (exists_value (l m)).imp fun _ v => ⟨v, (q a m).trans v⟩) p
  refine eq_of_le_of_rk_le (fun v n => ?_) (by simp)
  rw [show v = e' v by simpa [sub_eq_zero] using (HasValue.one.sub a).mem (Y := ⊥) n (by simp +contextual [f])]
  exact b.mem (X := ⊤) (by simp) fun _ _ => m _

theorem norm_le (β : integralOperators₄ x →+* Op N) (a) : ‖β a‖ ≤ ‖a.1‖ := by
  obtain ⟨y, e⟩ := h.exists_spec β
  simpa only [e, y.rk_eq] using! rk_mono (y.map_le a.1.graph .snd)

end HasBases

@[simp] theorem mem_integralOperators_id (a : Op F) : a ∈ integralOperators₄ (Emb.id F).toSpec := mem_integralOperators_iff_graph.2 ⟨a, rfl⟩

end

variable [Tensor F]

instance [Sited Ω] (x : Galois.Point F Ω) : IsInvariantSubring Sym (integralOperators₄ x.toSpec) :=
  ⟨fun g _ m => let ⟨b, (e : x _ = _)⟩ := mem_integralOperators_iff_graph.1 m; mem_integralOperators_iff_graph.2 ⟨g • b, by simp [x.map_perm, e]⟩⟩

theorem HasBases.exists_point [Sited Ω] [Sited N] {x : Galois.Point F Ω} (h : HasBases x.toSpec) (β : integralOperators₄ x.toSpec →+* Op N)
    (c : ∀ (g : Sym) a, β (g • a) = g • β a) : ∃ y : Galois.Point F N, ∀ a, y a.1.graph = (β a).graph := by
  obtain ⟨y, e⟩ := h.exists_spec β
  have q (g) {a} (m : a ∈ integralOperators₄ x.toSpec) : y (perm g a.graph) = (g • β ⟨a, m⟩).graph := by rw [← c, ← e, ← Op.graph_smul]; rfl
  exact ⟨⟨y, fun g => h.ext (y := ⟨y.toLax.comp (perm g).toLax, by simp⟩) (z := ⟨(perm g).toLax.comp y.toLax, by simp⟩)
    (fun a m => mem_integralOperators_iff_graph.2 ⟨_, q g m⟩) fun a m => by simp [q g m, e ⟨a, m⟩]⟩, e⟩

theorem hasBases_of_onto [Tensor Ω] [Complete Ω] [IsRich Ω] {x : Galois.Point F Ω} (o : Onto x) : HasBases x.toSpec := by
  have ext {ι κ : Type} [Finite ι] [Finite κ] (Γ : F.Sub (ι ⊕ κ)) (h : poles x.toSpec Γ = ⊥) :
      ∃ a : F.Map ι κ, pol x.toSpec a ≤ 0 ∧ (∀ u w, Γ.Rel u w → a u = w) ∧ ∀ v, a v ∈ Γ.map .snd := by
    obtain ⟨D, i⟩ := Laurent.exists_isCompl_of_richOperatorField rich_top ((x Γ).map .fst)
    obtain ⟨D, rfl⟩ := o D
    let Δ := Γ ⊔ D.prod ⊥
    have top : (x Δ).map .fst = ⊤ := top_unique (by grw [← x.sup_le, Lin.Sub.map_sup]; simp [i.sup_eq_top])
    have all : Δ.map .fst = ⊤ := rk_eq_card.1 ((rk_le_card _).antisymm (by simpa [top] using rk_mono (x.map_le Δ .fst)))
    have size : rk Δ ≤ Nat.card ι := by
      have a := rk_poles x.toSpec Γ; have b := rk_sup_add_inf ((x Γ).map .fst) (x D); have c := rk_sup_le Γ (D.prod ⊥)
      simp [h, i.sup_eq_top, i.inf_eq_bot] at a b c; linarith
    let a := Lin.Map.ofGraph Δ all (rk_eq_zero.1 ((rk_nonneg _).antisymm' ((rk_poles (Emb.id F).toSpec Δ).trans_le (by simpa [all]))))
    refine ⟨a, by simp [pol_eq, a, top], fun u w r => a.rel_graph.1 ((show Γ ≤ a.graph by simp [a, Δ]) r), fun v => ?_⟩
    exact (show a.graph.map .snd ≤ Γ.map .snd by simp [a, Δ, Lin.Sub.map_sup]) (mem_map_snd.2 ⟨v, a.rel_graph.2 rfl⟩)
  intro ι _ κ _ X l
  have swap {N : Lin} (Γ : N.Sub (ι ⊕ κ)) : Γ.relSymm = Γ.reindex (.sumComm ι κ) := by
    ext v; rw [mem_reindex, relSymm, Lin.Sub.mem_comap]; congr! 1; ext (_ | _) <;> simp
  obtain ⟨Y, -, -, -, r⟩ := (rich_top (Ω := Ω)).exists_between (N' := (⊥ : Ω.Sub κ)) (N := ⊤) (t := rk X) trivial trivial bot_le (by simp [rk_nonneg]) (by simpa)
  obtain ⟨Y, rfl⟩ := o Y
  obtain ⟨Γ, g, g'⟩ := Reduction.Valuation.exists_unit o (A := X) (B := Y) bot_le bot_le (by simpa using r.symm)
  obtain ⟨a, p, f, -⟩ := ext Γ (g'.slack.trans x.map_bot)
  have s : x.toSpec Γ.relSymm = (x Γ).relSymm := by rw [swap, swap]; exact x.map_reindex Γ _
  obtain ⟨b, q, f', m⟩ := ext Γ.relSymm (Eq.trans (by rw [poles, s]; ext; rw [mem_comap_inr, mem_comap_inl]; simp) (g'.kernel.trans x.map_bot))
  refine ⟨a, b, p, q, fun v n => ?_, fun w => g.source.le (mem_map_fst.2 (by simpa using mem_map_snd.1 (m w)))⟩
  obtain ⟨w, r⟩ := mem_map_fst.1 (g.source.ge n)
  exact f' _ _ (by simpa [f _ _ r])

variable [Complete F]

theorem hasBases [Tensor Ω] [Complete Ω] {x : Galois.Point F Ω} {C} (h : Reduction.Valuation.HasConstants x C) : HasBases x.toSpec := by
  obtain ⟨k, _, _, _, ρ, j, o, -, e⟩ := h.exists_onto
  have q {ι κ : Type} [Finite ι] [Finite κ] (a : F.Map ι κ) : pol x.toSpec a = pol ρ.toSpec a := by
    rw [pol, pol, poles, poles, ← j.rk_eq, j.map_comap, e]
  simpa only [HasBases, q] using hasBases_of_onto o

variable [IsRich F]

theorem hasBases_id : HasBases (SitedFieldEmbedding.id F).toPoint.toSpec := hasBases_of_onto fun _ _ Y => ⟨Y, rfl⟩

theorem rk_sup_eq_of_forall_integral [Ranked N] {y : Spec F N} (h : ∀ a, a ∈ integralOperators₄ y) (X Y : F.Sub ι) : rk (y X ⊔ y Y) = rk (X ⊔ Y) := by
  have : ComplementedLattice (F.Sub ι) := ⟨Laurent.exists_isCompl_of_richOperatorField rich_top⟩
  obtain ⟨C, c⟩ := exists_isCompl (X ⊓ Y)
  obtain ⟨D, l, i⟩ := (show Disjoint (Y ⊓ C) X from (disjoint_assoc.1 c.disjoint).symm).exists_isCompl
  obtain ⟨e, v⟩ := exists_value (poleOrder_nonpos_of_integralOperators_le (x := (Emb.id F).toSpec) (fun a _ => h a) (HasValue.pol_eq (x := (Emb.id F).toSpec) (a := projAlong i) (a' := projAlong i) rfl).le)
  have d : y X ⊓ y (Y ⊓ C) = ⊥ := bot_unique fun u ⟨m, n⟩ => by
    simpa [show e u = 0 by simpa using v.mem (Y := ⊥) m (by simp [projAlong_eq_zero])] using
      (v.sub .one).mem (Y := ⊥) n fun _ m => by simpa [sub_eq_zero, projAlong_eq_self] using l m
  have r₁ := rk_sup_add_inf (y X) (y (Y ⊓ C)); have r₂ := rk_sup_add_inf (X ⊓ Y) C
  simp only [d, c.sup_eq_top, c.inf_eq_bot, rk_bot, rk_top, y.rk_eq] at r₁ r₂
  exact (y.rk_sup_le X Y).antisymm (by
    linarith [rk_sup_add_inf X Y, rk_sup_add_inf Y C, rk_le_card (Y ⊔ C), rk_mono (sup_le_sup_left (y.mono (inf_le_left (a := Y) (b := C))) (y X))])

end SteinbergForms.Absolute.Valued
