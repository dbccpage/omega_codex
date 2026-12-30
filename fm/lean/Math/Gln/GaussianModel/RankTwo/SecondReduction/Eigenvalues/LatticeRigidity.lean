import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.OptimalLattice
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.LatticeCancellation
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.IntegralComplements
import Gln.GaussianModel.Foundations.Galois.Roots.AbsorbingFactor

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv
open scoped ENNReal NNReal

variable {K : Lin} [Tensor K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {R R' S : Set Site} {E' E : K.Sub Unit} {a b : K.Map ι κ}

theorem preserves_perm {Z : K.Sub μ} (g) (h : Preserves a Z) : Preserves ((perm g).onMap a) (perm g Z) := by
  rw [preserves_iff_rk, ← Hom.map_graph, ← perm_tens]; simpa only [Emb.rk_eq] using preserves_iff_rk.1 h

theorem preserves_of_indep {Z : K.Sub μ} (i : Indep a.graph Z) : Preserves a Z := preserves_iff_rk.2 (rk_tens i).ge

theorem pow_sum {L : Lin} (E : L.Sub Unit) : E.pow (ι ⊕ κ) = (E.pow ι).prod (E.pow κ) := by ext; simp

theorem rk_graph_inf_pow (h : Preserves a E) : rk (a.graph ⊓ E.pow _) = Nat.card ι * rk E := by
  rw [pow_sum, rk_graph_inf_prod, inf_eq_left.2 (pow_le_of_preserves h), rk_pow]

omit [Tensor K] in
theorem graph_inf_pow_fst (h : Preserves a E) : (a.graph ⊓ E.pow _).map .fst = E.pow ι := by
  ext x; rw [mem_map_fst]; simpa [Lin.Sub.Rel, Lin.Map.mem_graph] using fun m => h _ m

omit [Tensor K] in
theorem graph_inf_pow_snd (h : Preserves a E) : (a.graph ⊓ E.pow _).map .snd = a.image (E.pow ι) := by
  ext y; rw [mem_map_snd, Lin.Map.mem_image, pow_sum]
  refine exists_congr fun x => ?_
  have := @pow_le_of_preserves _ _ _ _ _ _ _ h x
  simp only [Lin.Sub.Rel, mem_inf, Lin.Map.mem_graph, mem_prod, Lin.Map.mem_preimage, Sum.elim_inl, Sum.elim_inr] at this ⊢; grind

section
variable (c : Cancel S E' E)

def acting : OpRing K := (OpRing.ofClass (On c.newᶜ)).inter ((preserving E').inter (preserving E))

theorem rk_down_graph (h : (acting c).Mem a) : rk (c.down a.graph) = Nat.card ι := by
  rw [c.rk_down h.1, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (pow_mono c.le : E'.pow (ι ⊕ κ) ≤ E.pow _), rk_graph_inf_pow h.2.1, rk_graph_inf_pow h.2.2, ← mul_sub, mul_div_cancel_right₀ _ c.pos.ne']

def cutHom : OpHom K K := .ofLax ⟨c.down, by simp, by simp, fun {_ _ _ _ f X Y} l =>
  (c.down_mono (l.trans (comap_mono f le_sup_left))).trans (by rw [c.down_comap le_sup_right, c.down_sup_kernel])⟩ (acting c) (rk_down_graph c)

variable {c}

theorem piece (h : (acting c).Mem a) : On c.newᶜ (a.graph ⊓ E.pow _ ⊔ E'.pow _) ∧ a.graph ⊓ E.pow _ ⊔ E'.pow _ ≤ E.pow _ ∧
    (a.graph ⊓ E.pow _ ⊔ E'.pow _).map .fst = E.pow ι := by
  have : On c.newᶜ a.graph := h.1
  have := c.off_new c.on_top; have := c.off_new c.on_bot
  exact ⟨by in_class, sup_le inf_le_right (pow_mono c.le), by rw [Lin.Sub.map_sup, graph_inf_pow_fst h.2.2, pow_sum, map_fst_prod, sup_eq_left.2 (pow_mono c.le)]⟩

theorem exists_cut (h : (acting c).Mem a) : ∃ b, (cutHom c).Rel a b := by
  obtain ⟨o, l, e⟩ := piece h
  exact (exists_graph_of_rk (by simpa [e] using (c.down_map o l .fst).symm) (rk_down_graph c h).le).imp fun _ e => ⟨h, e.symm⟩

theorem rk_cut (h : (cutHom c).Rel a b) : (rk E - rk E') * rk b.range = exc (a.image (E.pow ι)) (E'.pow κ) := by
  obtain ⟨o, l, -⟩ := piece h.1
  have e : c.down (a.graph ⊓ E.pow _ ⊔ E'.pow _) = b.graph := by simpa using h.2
  rw [← graph_map_snd, ← e, ← c.down_map o l, c.rk_down (Class.map _ o), mul_div_cancel₀ _ c.pos.ne', inf_eq_left.2 (map_le_iff.2 (l.trans (pow_le_comap ..))),
    Lin.Sub.map_sup, graph_inf_pow_snd h.1.2.2, pow_sum, map_snd_prod, exc, exc, sup_right_idem]

variable [ValuedField K]

theorem poleLen_cutHom (i : IntegralCancel c) (h : (cutHom c).Rel a b) :
    .ofReal (rk E - rk E') * poleLen b.graph = lossLen .fst (a.graph ⊓ E.pow _ ⊔ E'.pow _) := by
  obtain ⟨o, l, -⟩ := piece h.1
  rw [← i.lossLen_down o le_sup_right l, c.down_sup_kernel, c.down_inf_source, show c.down a.graph = b.graph from h.2, lossLen_fst b.graph_total]

theorem integral_cut (i : IntegralCancel c) (h : (cutHom c).Rel a b) (z : poleLen a.graph = 0) : poleLen b.graph = 0 := by
  suffices lossLen .fst (a.graph ⊓ E.pow _ ⊔ E'.pow _) ≤ 0 by simpa [← poleLen_cutHom i h, (sub_pos.1 c.pos).not_ge] using this
  refine le_trans ?_ (z ▸ le_self_add.trans (poleLen_cut (pow_le_of_preserves h.1.2.2)).1)
  rw [← pow_sum, lossLen, lossLen, (piece h.1).2.2, graph_inf_pow_fst h.1.2.2]
  exact iSup₂_mono fun θ p => by gcongr; exact le_sup_left

end

variable [ValuedField K]

def cut (x : Eigenspace K R) {E' E : x.Ω.Sub Unit} {c : Cancel S E' E} (i : IntegralCancel c) (l : R ⊆ R') (s : S ∪ c.new ⊆ R') : Eigenspace K R' where
  toValuedExt := x.toValuedExt
  hom := x.hom.trans (cutHom c)
  map_perm := by
    rintro _ _ _ _ a b g f ⟨a', h, ⟨o, p, q⟩, e⟩
    have fS t (m : t ∈ S) := f t (s (.inl m))
    refine ⟨_, x.map_perm (fun t m => f t (l m)) h, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact show On _ _ by simpa only [g.image_compl, Site.image_of_fix fun t m => f t (s (.inr m)), Hom.map_graph] using On.image o g
    · exact show Preserves _ _ from On.fixed c.on_bot fS ▸ preserves_perm g p
    · exact show Preserves _ _ from On.fixed c.on_top fS ▸ preserves_perm g q
    · rw [← Hom.map_graph, ← Hom.map_graph, ← e]; exact (c.perm_down (fun t m => f t (s m)) _).symm
  off {_ _ _ _ a} o p :=
    have k : On R'ᶜ (x.emb.onMap a).graph := by simpa only [Hom.map_graph] using x.emb.on o
    ⟨_, x.off (On.mono o (by grind)) p, ⟨On.mono k (by grind), preserves_of_indep (On.indep k c.on_bot (by grind)),
      preserves_of_indep (On.indep k c.on_top (by grind))⟩, c.down_off (On.mono k (by grind))⟩
  integral := fun ⟨_, h, k⟩ z => integral_cut i k (x.integral h z)

structure SiteAbsorption (K : Lin) [Sited K] (R R' : Set Site) where
  ρ : Perm Site
  shift : Emb K K
  image : ρ '' R = R'
  copy {ι κ : Type} [Finite ι] [Finite κ] (a : K.Map ι κ) :
    ∃ g : Perm Site, (∀ t ∈ R, g t = t) ∧ shift.onMap a = (perm g).onMap a ∧ On (R ∪ R'ᶜ) ((perm g).onMap a).graph
  off {ι : Type} [Finite ι] {X : K.Sub ι} : On Rᶜ X → shift X = perm ρ X
  map_perm {ι : Type} [Finite ι] {g : Perm Site} (X : K.Sub ι) : (∀ t ∈ R, g t = t) → shift (perm g X) = perm (ρ * g * ρ⁻¹) (shift X)

omit [ValuedField K] in
theorem nonempty_siteAbsorption (inf : R.Infinite) (l : R ⊆ R') (c : R'.Countable) : Nonempty (SiteAbsorption K R R') := by
  classical
  obtain ⟨ρ, e⟩ : ∃ ρ : Perm Site, ρ '' R = R' := by
    have := inf.to_subtype; have := (inf.mono l).to_subtype; have := c.to_subtype; have := (c.mono l).to_subtype
    obtain ⟨e⟩ : Nonempty (R ≃ R') := inferInstance
    obtain ⟨ρ, h⟩ := Site.exists_perm (u := fun t : R => t.1) (v := fun t => (e t).1) (by simp [Subtype.val_inj])
    exact ⟨ρ, Set.ext fun t => ⟨fun ⟨s, m, k⟩ => k ▸ h ⟨s, m⟩ ▸ (e _).2, fun m => ⟨_, (e.symm ⟨t, m⟩).2, by simp [h]⟩⟩⟩
  have mem t : ρ t ∈ R' ↔ t ∈ R := by simp [← e]
  let j t := if t ∈ R then t else ρ t
  obtain ⟨s, h⟩ := exists_shift K (j := j) fun x y => by have := ρ.injective.eq_iff (a := x) (b := y); grind
  refine ⟨ρ, s, e, fun a => ?_, fun o => h.eq o (by grind), fun {_ _ g} X f => (h.comp (isShift_perm g)).congr ((isShift_perm _).comp h) (on_univ X) fun t _ => ?_⟩
  · obtain ⟨S, c, o⟩ := exists_on a.graph
    obtain ⟨g, k⟩ := Site.exists_extend ((Set.Countable.mono l ‹_›).union c) h.injective.injOn
    exact ⟨g, by grind, Lin.Map.graph_injective (by simpa using h.eq o fun t m => k t (.inr m)),
      by rw [← Hom.map_graph]; exact On.mono (On.image o g) (by grind)⟩
  · by_cases m : t ∈ R
    · simp [j, m, f t m, f (ρ.symm t) ((mem _).1 (by simpa using l m))]
    · simp [j, m, show g t ∉ R from fun k => m (g.injective (f _ k) ▸ k)]

def SiteAbsorption.apply (A : SiteAbsorption K R R') (x : Eigenspace K R') : Eigenspace K R where
  toValuedExt := x.toValuedExt
  hom := ⟨fun a b => x.hom.Rel (A.shift.onMap a) ((perm A.ρ).onMap b),
    fun h k => Lin.Map.graph_injective ((perm A.ρ).eq_iff.1 (by rw [Hom.map_graph, Hom.map_graph, x.hom.unique h k])),
    fun f => by simpa using x.hom.ofMat f, fun h k => by simpa using x.hom.comp h k, fun h k => by simpa using x.hom.pair h k⟩
  map_perm {_ _ _ _ a b g} f h := by
    have := x.map_perm (g := A.ρ * g * A.ρ⁻¹) (fun t m => by obtain ⟨t, k, rfl⟩ := A.image.ge m; simp [f t k]) h
    dsimp only; convert this using 1 <;> refine Lin.Map.graph_injective ?_ <;> simp only [← Hom.map_graph]
    exacts [A.map_perm _ f, by simp only [perm_mul, perm_inv_perm]]
  off {_ _ _ _ a} o p := by
    have := x.off (a := (perm A.ρ).onMap a) (by simpa only [A.ρ.image_compl, A.image, Hom.map_graph] using On.image o A.ρ) (by simpa)
    dsimp only; convert this using 1 <;> refine Lin.Map.graph_injective ?_ <;> simp only [← Hom.map_graph]
    exacts [A.off o, (x.emb.map_perm ..).symm]
  integral {_ _ _ _ a b} h z := by
    obtain ⟨g, -, e, -⟩ := A.copy a
    simpa using x.integral h (by simpa [e])

namespace Space
variable {x : Space K R}

theorem exists_piece (A : SiteAbsorption K R R') {E' E : x.Ω.Sub Unit} {c : Cancel S E' E} (i : IntegralCancel c) (l : R ⊆ R') (s : S ∪ c.new ⊆ R') :
    ∃ y : Space K R, ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {a' b} (u v), x.hom.Rel (A.shift.onMap a) a' → (cutHom c).Rel a' b →
      y.cost u v a = size u v b.graph := by
  refine ⟨⟨A.apply (cut x.toEigenspace i l s), fun {_ _ _ _ _ _ _ _ a b} ⟨_, _, h, _⟩ ⟨_, _, k, _⟩ => ?_⟩, fun {_ _ _ _ a a' b} u v h k => ?_⟩
  · obtain ⟨g, f, e, -⟩ := A.copy a; obtain ⟨g', f', e', -⟩ := A.copy b
    have := x.commutes ⟨_, h⟩ ⟨_, k⟩
    rw [e, e', ← Hom.map_graph, ← Hom.map_graph] at this
    exact ((this.of_perm f).symm.of_perm f').symm
  · have e : (perm A.ρ).onMap ((perm A.ρ⁻¹).onMap b) = b := Lin.Map.graph_injective (by simp only [← Hom.map_graph, perm_perm_inv])
    rw [← size_perm A.ρ⁻¹, Hom.map_graph]; rw [← e] at k
    exact eq_size_graph_of_rel_for_cost ⟨A.apply (cut x.toEigenspace i l s), _⟩ (a' := (perm A.ρ⁻¹).onMap b) (Exists.intro _ ⟨h, k⟩)

theorem Extreme.exists_copy (h : x.Extreme) (inf : R.Infinite) (l : R ⊆ S) (cS : S.Countable) {E : x.Ω.Sub Unit} (o : On S E) (hb : E ≠ ⊥) (ht : E ≠ ⊤)
    (inv : ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {a'}, x.hom.Rel a a' → On (R ∪ Sᶜ) a.graph → Preserves a' E)
    {a'} (r : x.hom.Rel a a') (fin : poleLen a'.graph ≠ ∞) : ∃ (g : Perm Site) (b : x.Ω.Map ι κ), (∀ t ∈ R, g t = t) ∧ perm g a'.graph = b.graph ∧
      On (R ∪ Sᶜ) b.graph ∧ Preserves b E ∧ rk (red b.graph ⊓ (red E).pow _) = Nat.card ι * rk E ∧ rk (b.ker ⊓ E.pow ι) = rk b.ker * rk E := by
  obtain ⟨c₁, i₁, -⟩ := exists_integralCancel hb.bot_lt cS (Class.bot _) o cS
  obtain ⟨c₂, i₂, -⟩ := exists_integralCancel ht.lt_top cS o (Class.top _) cS
  have l' : R ⊆ S ∪ c₁.new ∪ c₂.new := by grind
  obtain ⟨A⟩ := nonempty_siteAbsorption (K := K) inf l' ((cS.union c₁.countable).union c₂.countable)
  obtain ⟨y₁, e₁⟩ := exists_piece A i₁ l' (by grind)
  obtain ⟨y₂, e₂⟩ := exists_piece A i₂ l' (by grind)
  let s := ENNReal.ofReal (rk E); let t := ENNReal.ofReal (1 - rk E)
  have p₁ : 0 < rk E := by simpa using c₁.pos
  have p₂ : 0 < 1 - rk E := by simpa using c₂.pos
  have one : s + t = 1 := by rw [← ENNReal.ofReal_add p₁.le p₂.le]; simp
  have key {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {a'} (r : x.hom.Rel a a') : ∃ (g : Perm Site) (b b₁ b₂ : x.Ω.Map ι κ), (∀ t ∈ R, g t = t) ∧
      perm g a'.graph = b.graph ∧ On (R ∪ Sᶜ) b.graph ∧ Preserves b E ∧
      (∀ u v, x.cost u v a = size u v b.graph ∧ y₁.cost u v a = size u v b₁.graph ∧ y₂.cost u v a = size u v b₂.graph) ∧
      s * poleLen b₁.graph + t * poleLen b₂.graph = lossLen .fst (b.graph ⊓ E.pow _) + lossLen .fst (b.graph ⊔ E.pow _) ∧
      rk E * rk b₁.range = rk (b.image (E.pow ι)) ∧ (1 - rk E) * rk b₂.range = exc b.range (E.pow κ) := by
    obtain ⟨g, f, e, o⟩ := A.copy a
    have r' := x.map_perm f r
    have p := inv r' (On.mono o (by grind))
    replace o := x.on_hom (cS.mono l) r' o
    have := c₁.disjoint; have := c₂.disjoint
    obtain ⟨b₁, h₁⟩ := exists_cut (c := c₁) ⟨On.mono o (by grind), (Preserves _).bot, p⟩
    obtain ⟨b₂, h₂⟩ := exists_cut (c := c₂) ⟨On.mono o (by grind), p, (Preserves _).top⟩
    rw [← e] at r'
    refine ⟨g, _, b₁, b₂, f, Hom.map_graph _, On.mono o (by grind), p, fun u v => ⟨by rw [x.eq_size_graph_of_rel_for_cost r, ← Hom.map_graph, size_perm], e₁ u v r' h₁, e₂ u v r' h₂⟩,
      ?_, by simpa using rk_cut h₁, by simpa using rk_cut h₂⟩
    simpa using congr($(poleLen_cutHom i₁ h₁) + $(poleLen_cutHom i₂ h₂))
  have mean : MeanLE y₁.latticeTypeCost y₂.latticeTypeCost x.latticeTypeCost := ⟨s, t, by positivity, by positivity, one, fun j => le_iInf₂ fun a' r => by
    obtain ⟨-, b, b₁, b₂, -, -, -, p, e, pole, r₁, r₂⟩ := key r
    replace p := pow_le_of_preserves p
    have k := (poleLen_cut p).1
    have : rk E * rk b₁.range + (1 - rk E) * rk b₂.range ≤ rk b.range := by
      rw [r₁, r₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_mono (le_inf (b.image_mono le_top) (Lin.Map.image_le_iff.2 p))]
    replace this := ENNReal.ofReal_le_ofReal this
    rw [ENNReal.ofReal_add (mul_nonneg p₁.le (rk_nonneg _)) (mul_nonneg p₂.le (rk_nonneg _)), ENNReal.ofReal_mul p₁.le, ENNReal.ofReal_mul p₂.le] at this
    rw [← pow_sum, ← pole] at k
    rw [← x.eq_size_graph_of_rel_for_cost r]; simp only [latticeTypeCost, e, size_graph]
    grw [← k, ← this]; exact le_of_eq (by ring)⟩
  obtain ⟨g, b, b₁, b₂, f, eq, o, p, e, pole, r₁, -⟩ := key r
  have same v : size 1 v b₁.graph = size 1 v b.graph ∧ size 1 v b₂.graph = size 1 v b.graph := by
    obtain ⟨j, k⟩ := exists_index R one_ne_zero v a
    simpa only [k, e] using And.intro (congrFun (h _ _ mean) j) (congrFun (h _ _ mean.symm) j)
  have q : poleLen b₁.graph = poleLen b.graph ∧ poleLen b₂.graph = poleLen b.graph := by simpa [size] using same 0
  rw [← poleLen_perm g, eq] at fin
  rw [q.1, q.2, ← add_mul, one, one_mul, pow_sum] at pole
  refine ⟨g, b, f, eq, o, p, ?_, ?_⟩
  · have := red.map_inf_iff.2 (((poleLen_cut (pow_le_of_preserves p)).2 fin pole.le).antisymm (red.sup_le ..))
    rw [← pow_sum, Lax.map_pow] at this
    rw [← this, red.rk_eq, rk_graph_inf_pow p]
  · have k : rk b₁.range = rk b.range := by simpa [size_graph, q.1, ENNReal.add_right_inj fin] using (same 1).1
    have := b.rk_exact (E.pow ι)
    rw [inf_comm, ← r₁, k, rk_pow, ← b.rk_ker_add_range] at this; linarith

end Space

end RankTwoForms.Eigen
