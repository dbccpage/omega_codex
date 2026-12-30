import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.GenericIntegers
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.CyclicVariable
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.CommutingKernels
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.RankModuloPrime

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField Orbits Points Polynomial
open GaussianFoundations.Motives (Qbar)

theorem isPart_range {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] {E : SubField K} (h : IsPart E) (e : PartialFieldEmb E K') : IsPart e.range := by
  obtain ⟨I, _, s, _, A, f, rfl⟩ := h
  have m := SubField.gen_le.1 (le_refl (SubField.gen A))
  refine ⟨I, ‹_›, s, _, fun i => e (A i), fun i => (f i).imp fun _ => .imp_right (e.on (m i)), le_antisymm ?_ (SubField.gen_le.2 fun i => e.range_self (m i))⟩
  let N : SubField K := ⟨e.toPHom.preimage (SubField.gen fun i => e (A i)).toClass, e.closed_preimage (SubField.closed _) (SubField.closed _),
    fun g _ x => ⟨SubField.perm_mem _ g x.1, show SubField.gen _ (e _) from e.map_perm g x.1 ▸ SubField.perm_mem _ g x.2⟩⟩
  exact (e.range_le).2 fun _ _ _ x => ((SubField.gen_le (F := N)).2 (fun i => ⟨m i, SubField.gen_le.1 le_rfl i⟩) x).2

theorem hasTwists_off {K : Lin} [Tensor K] [ValuedField K] {S : Set Site} {E : SubField K} (c : S.Countable) (h : E.HasTwists) : (off S E).HasTwists := fun t p => by
  obtain ⟨Z, m, e⟩ := h t p; obtain ⟨g, o⟩ := exists_on_compl c Z
  exact ⟨_, ⟨E.perm_mem g m, o⟩, by simpa using congrArg (move g ·) e⟩

theorem Shared.isValued {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {S} {E : SubField K} (φ : Shared K' S E) (c : S.Countable)
    (h : E.HasTwists) : φ.IsValued := .of_test (hasTwists_off c h) fun _ _ _ _ f _ x _ => φ.test_eq f x

inductive Name
  | shear (n : ℕ) | carry (n j : ℕ) | dilate (n : ℕ) | rem (n : ℕ) (k : ℤ) (ε : ℚ) | period (n l : ℕ) | stair | scalar | flag (t : ℚ)
  deriving Countable

@[reducible] def Name.blocks : Name → Type
  | shear n | carry n _ | dilate n | rem n _ _ => Fin n
  | _ => Unit

instance (a : Name) : Finite a.blocks := by cases a <;> infer_instance

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {κ κ' : Type} [Finite κ] [Finite κ'] {S : Set Site}

def Letter.op {A : Frame W (.N τ)} (Λ : Letter A) (p : Qbar) : ∀ a : Name, L.Map a.blocks a.blocks
  | .shear _ => shear _ Λ.both.toActs
  | .carry _ j => carry _ Λ.both.toActs j
  | .dilate _ => dilate _ A.toActs fun _ => p
  | .rem _ k ε => A.rem _ ((Width.N τ).root k ε)
  | .period n l => period (.N τ) Λ.long.toActs n l
  | .stair => stair (.N τ) Λ.long.toActs fun _ => p
  | .scalar => weight Λ.long.toActs fun i _ => p ^ τ.N i
  | .flag t => proj Λ.long.toActs fun i v => τ.N i - v % τ.N i ≤ (Width.N τ).len t i

abbrev Letter.name {A : Frame W (.N τ)} (Λ : Letter A) (a : Name) (p : RayPrime) := (Λ.op (intEmb p.gen) a).graph

theorem Letter.on_name {A : Frame W (.N τ)} (Λ : Letter A) (a p) : On Λ.both.sites (Λ.name a p) := by
  have k {w} (h : IsWeight Adm w) : On Λ.both.sites (weight Λ.long.toActs w).graph := Λ.sites_both ▸ On.inr (Λ.long.on_act h.entries)
  cases a
  exacts [hasMap_shear Λ.both.on_act, hasMap_carry Λ.both.on_act _, Λ.sites_both ▸ On.inl (A.on_op _ _ (isOper_dilate (const_mem_integers _)).block),
    Λ.sites_both ▸ On.inl (A.on_op _ _ (isMonic_at (Q := .N τ) (const_mem_integers _) _).rem.block), k (isWeight_ite fun i v => v / τ.N i % _ = _),
    k fun _ => Powers.adm _ ((Width.Linear.short (Q := .N τ)).mono (.of_forall fun _ => Nat.sub_le ..)),
    k fun _ => Powers.adm _ (Width.Linear.short (Q := .N τ)), k (isWeight_ite _)]

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {Φ : HugePrime Q W} {F : Far W} [F.Principal] [Countable F.I] {σ : Φ.Copy F}

theorem names_graph_of_renames {e : κ ≃ κ'} {f : RayPrime → L.Map κ κ} {g : RayPrime → _} (h : σ.IsLimitRepresentation fun p => (f p).graph) (r : ∀ p, Renames e (f p) (g p)) :
    σ.IsLimitRepresentation fun p => (g p).graph := by
  have k (p) : (g p).graph = (f p).graph.reindex (e.sumCongr e) := by
    ext x; simp [Lin.Map.mem_graph, funext_iff, r p fun k => x (.inl k), e.surjective.forall]
  obtain ⟨S, c, o⟩ := exists_on_family fun p => (f p).graph
  have := HasLim.of_on c fun i => o (Φ.p i)
  constructor <;> simp only [k, HugePrime.named, ValuedLimit.lim_reindex, Lax.map_reindex]
  exacts [σ.field.reindex h.mem, (σ.emb.map_reindex _ h.mem).trans (congrArg _ h.eq)]

omit [Countable F.I] in
theorem hasMap_range_and_symm_onMap_eq {f : L.Map κ κ} {g : F.K.Map κ κ} (h : σ.IsLimitRepresentation fun _ => f.graph) (e : g.graph = F.limit.lim fun _ => f.graph) :
    σ.emb.range.HasMap g ∧ σ.emb.symm.onMap g = (Φ.diag.comp Φ.baseSubspaceEmb).onMap f := by
  have m : σ.emb.range.HasMap g := ⟨_, h.mem, h.eq.trans e.symm⟩
  exact ⟨m, Lin.Map.graph_injective (by rw [PHom.graph_onMap _ m, e, ← h.eq, σ.emb.symm_apply_apply h.mem, ← Hom.map_graph]; rfl)⟩

theorem graph_weight {B} {ℬ : Ordinary (F.low.mul F.low) F.Integral F.K} (b : F.IsLimit (Q := fun _ => (Width.N τ).mul (.N τ)) (hQ := (F.low.mul F.low).poly) (fun _ => B) ℬ)
    {w} (h : IsWeight F.Integral w) : (weight ℬ.toActs w).graph = F.limit.lim fun i => (weight B.toActs fun n => w (i, n)).graph := b.act h.entries

section
variable {B : Frame W ((Width.N τ).mul ((Width.N τ).mul (.N τ)))} {𝒥 : Ordinary (F.low.mul (F.low.mul F.low)) F.Integral F.K}
  (j : F.IsLimit (hQ := (F.low.mul (F.low.mul F.low)).poly) (fun _ => B) 𝒥)
include j

theorem graph_plane {a} (h : Entries Adm a) : (𝒥.op (plane F.low (F.low.mul F.low) κ) (plane F.low (F.low.mul F.low) κ) fun i => a i.2).graph =
    F.limit.lim fun _ => (B.op (plane (.N τ) ((Width.N τ).mul (.N τ)) κ) (plane (.N τ) ((Width.N τ).mul (.N τ)) κ) a).graph :=
  .trans (congrArg Lin.Map.graph (by simp only [Acts.op, Acts.blocks]; rfl)) (j.graph_op_eq_lim_graph_op _ _ h)

theorem graph_shear : (shear κ 𝒥.toActs).graph = F.limit.lim fun _ => (shear κ B.toActs).graph := by
  rw [shear, shear, ← graph_plane j (entries_ite _)]; rfl

theorem graph_carry (k) : (carry κ 𝒥.toActs k).graph = F.limit.lim fun _ => (carry κ B.toActs k).graph := by
  rw [carry, carry, diag, diag, ← graph_plane j (entries_indicator _)]; rfl

end

namespace Letter
variable {P : F.Polys} {Λ : Letter P.frame} (h : ∀ a, σ.IsLimitRepresentation (Λ.name a))
include h

theorem names_graph_blocks (κ : Type) [Finite κ] : (σ.IsLimitRepresentation fun _ => (shear κ Λ.both.toActs).graph) ∧ (∀ j, σ.IsLimitRepresentation fun _ => (carry κ Λ.both.toActs j).graph) ∧
    (σ.IsLimitRepresentation fun p => (dilate κ P.frame.toActs fun _ => intEmb p.gen).graph) ∧ ∀ (k : ℤ) (ε : ℚ), σ.IsLimitRepresentation fun _ => (P.frame.rem κ ((Width.N τ).root k ε)).graph := by
  obtain ⟨n, e, u, v⟩ := exists_renames (Q := .N τ) (R := Adm) (L := L) κ
  have a : Renames e (shear _ Λ.both.toActs) (shear κ Λ.both.toActs) :=
    v Λ.both.toActs fun _ _ => .of fun p' p => if p'.1 = p.1 ∧ p'.2.1 = p.1 + p.2 then 1 else 0
  have b (j) : Renames e (carry _ Λ.both.toActs j) (carry κ Λ.both.toActs j) :=
    v Λ.both.toActs fun _ i => .diagonal fun p => if (p.1.1 + p.2.1 % τ.N i) / τ.N i = j then 1 else 0
  have c (p : RayPrime) : Renames e (Λ.op (intEmb p.gen) (.dilate n)) (dilate κ P.frame.toActs fun _ => intEmb p.gen) := u _ _
  have d (k ε) (p : RayPrime) : Renames e (Λ.op (intEmb p.gen) (.rem n k ε)) (P.frame.rem κ ((Width.N τ).root k ε)) := u _ _
  exact ⟨names_graph_of_renames (h (.shear n)) fun _ => a, fun j => names_graph_of_renames (h (.carry n j)) fun _ => b j,
    names_graph_of_renames (h (.dilate n)) c, fun k ε => names_graph_of_renames (h (.rem n k ε)) (d k ε)⟩

theorem symm_kernelAt_eq_diag_baseSubspace (k : ℤ) (ε) : σ.emb.range (kernelAt κ P.low.toActs (fun _ => k) ε) ∧
    σ.emb.symm (kernelAt κ P.low.toActs (fun _ => k) ε) = Φ.diag (Φ.old (kernelAt κ P.frame.toActs (fun _ => k) ε)) := by
  have i : (fun _ => k : F.scale → Qbar) ∈ integralFunctions₂ F.Integral := intCast_mem _ k
  have r (κ : Type) [Finite κ] (ε : ℚ) := hasMap_range_and_symm_onMap_eq (g := P.low.rem κ fun i => (X - C (k : Qbar)) ^ F.low.len ε i) ((names_graph_blocks h κ).2.2.2 k ε)
    (by rw [Acts.rem, P.isLimit_low.oper (isMonic_at (Q := F.low) i ε).rem]; rfl)
  have m := kernelAt_mem (κ := κ) (𝒜 := P.low.toActs) i σ.emb.range.closed fun n ε => (r _ ε).1.preimage (Class.bot _)
  refine ⟨m ε, Rat.denseRange_cast.induction_on ε (isClosed_eq (σ.emb.symm.continuous m (continuous_kernelAt i))
    ((Φ.diag.comp Φ.baseSubspaceEmb).continuous.comp (continuous_kernelAt (𝒜 := P.frame.toActs) (const_mem_integers k)))) fun ε => ?_⟩
  simp only [← HugePrime.baseSubspaceEmb_apply, ← SitedFieldEmbedding.comp_apply]
  rw [kernelAt, kernelAt, σ.emb.symm.map_preimage (r κ ε).1 (Class.bot _), Hom.map_preimage, (r κ ε).2, PHom.map_bot, Lax.map_bot]; rfl

theorem exists_images : ∃ J : Joint (F.low.mul F.low) P.low, Λ.long.sites = J.long.sites ∧ J.ContainsMatrices (fun i => intEmb (F.p i.1).gen) σ.emb.range ∧
    IsUniformiser F.low J.long (fun i => intEmb (F.p i.1).gen) ∧
      J.Images (ordinary Φ Λ.both).toActs (fun t => Φ.diag (Φ.old (flag (.N τ) Λ.long.toActs t))) σ.emb.symm := by
  obtain ⟨J, b, j⟩ := Λ.exists_joint
  have s (κ : Type) [Finite κ] := hasMap_range_and_symm_onMap_eq (names_graph_blocks h κ).1 (graph_shear j)
  have c (κ : Type) [Finite κ] (k) := hasMap_range_and_symm_onMap_eq ((names_graph_blocks h κ).2.1 k) (graph_carry j k)
  have f (t : ℚ) := hasMap_range_and_symm_onMap_eq (f := proj Λ.long.toActs fun i v => τ.N i - v % τ.N i ≤ (Width.N τ).len t i) (h (.flag t))
    (graph_weight b (isWeight_ite fun i v => F.low i - v % F.low i ≤ F.low.len t i))
  have m {κ : Type} [Finite κ] {f : F.K.Map κ κ} {A} (n : σ.IsLimitRepresentation A) (e : f.graph = F.limit.lim fun i => A (F.p i)) : f ∈ σ.emb.range.subring κ :=
    ⟨_, n.mem, n.eq.trans e.symm⟩
  have U := isUniformiser (F := F) (Q := (Width.N τ).mul (.N τ)) (hQ := (F.low.mul F.low).poly) (B := Λ.long) b
  refine ⟨J, (nonempty_of_neBot (F.𝒰 : Filter F.I)).elim b.sites, ⟨fun κ _ => (s κ).1, fun κ _ k => (c κ k).1, fun κ _ => m (names_graph_blocks h κ).2.2.1 ?_,
    fun _ _ k ε => (symm_kernelAt_eq_diag_baseSubspace h k ε).1, fun n l => m (h (.period n l)) (graph_weight b (isWeight_ite fun i v => v / F.low i % n = l)),
    m (h .stair) (graph_weight b (U.isWeight 1 (n := fun i v => F.low i - v % F.low i) (by simp [Width.len]))),
    m (h .scalar) (graph_weight b (U.isWeight 1 (n := fun i _ => F.low i) (by simp [Width.len]))), fun t => (f t).1.image (Class.top _)⟩, U,
    Λ.joint.ratio, fun κ _ => (s κ).2.trans (shear_map _).symm, fun κ _ k => (c κ k).2.trans (carry_map _ k).symm, fun t => ?_⟩
  · rw [dilate, P.isLimit_low.oper (isOper_dilate (mem_integers_iff_forall_short_pow.2 U.powers))]; rfl
  refine (σ.emb.symm.map_image (f t).1 (Class.top _)).trans ?_
  rw [(f t).2, PHom.map_top, ← HugePrime.baseSubspaceEmb_apply, ← SitedFieldEmbedding.comp_apply, flag, Hom.map_image, Lax.map_top]; rfl

theorem eventually_isCyclic : ∀ᶠ c in generic F, ∀ {S β ϖ}, S.Countable → Disjoint P.frame.sites S →
    Generators (fun t => Φ.diag (Φ.old (flag (.N τ) Λ.long.toActs t))) Λ.long.sites S β ϖ →
      ∃ φ : Shared Φ.Star S (adjoin P.low.toActs σ.emb.range (equation F c)), φ.IsValued ∧ IsCyclic σ.emb.symm (ordinary Φ Λ.both).toActs β ϖ φ := by
  obtain ⟨J, e, N, U, I⟩ := exists_images h
  filter_upwards [J.generic_inv (J.sites_both ▸ e ▸ P.sites_frame ▸ P.frame.finite.union Λ.long.finite) (isPart_range σ.part σ.emb), generic_unit F]
    with c g u S β ϖ s d G
  obtain ⟨φ, k⟩ := N.exists_isCyclic U I g (comp_fst_mem_integers F (F.inv_mem u)) σ.valued.symm (e ▸ G) s (P.sites_frame ▸ d.symm)
  exact ⟨φ, φ.isValued s ((σ.valued.hasTwists σ.twists).mono (le_adjoin _ σ.emb.range _)), k⟩

theorem commuting (s : S.Countable) (d : Disjoint P.frame.sites S) {β ϖ}
    (G : Generators (fun t => Φ.diag (Φ.old (flag (.N τ) Λ.long.toActs t))) Λ.long.sites S β ϖ) : ∃ C : Class Φ.Star, Commuting S C ∧
      ∀ (κ : Type) [Finite κ] (k : ℤ) ε, C ((dilation κ (ordinary Φ Λ.both).toActs ϖ * each κ β).preimage (Φ.diag (Φ.old (kernelAt κ P.frame.toActs (fun _ => k) ε)))) := by
  obtain ⟨J, e, N, U, I⟩ := exists_images h
  obtain ⟨u, o, unit, t⟩ := N.exists_units U I σ.valued.symm (e ▸ G) (P.sites_frame ▸ d.symm)
  choose c sp using fun (a : ℕ → ℕ) (n : ∀ m n, m < n → a m ≠ a n) => (Λ.star Φ).exists_cuts (a := a) (fun n : ℕ => const_mem_integers n) fun j k l =>
    ⟨_, const_mem_integers (a j - a k)⁻¹, .of_forall fun _ => inv_mul_cancel₀ (sub_ne_zero.2 (mod_cast n j k l))⟩
  refine (exists_commuting c G.le s o unit).imp fun C r => ⟨r.1, fun κ _ k ε => ?_⟩
  have D : (On P.frame.sites).HasMap _ := P.sites_frame ▸ on_onMap (e := σ.emb.symm) (N.dilate κ) (P.low.on_oper (isOper_dilate (mem_integers_iff_forall_short_pow.2 U.powers)))
  have eq : Φ.diag (Φ.old (kernelAt κ P.frame.toActs (fun _ => k) ε)) = kernelAt κ (ordinary Φ P.frame).toActs (fun _ => k) ε :=
    (Hom.map_preimage (Φ.diag.comp Φ.baseSubspaceEmb).toHom).trans (congrArg₂ _ (Acts.map_op ..).symm (Lax.map_bot _))
  have := t (On.compl (on_kernelAt (κ := κ) (ordinary Φ P.frame) (const_mem_integers k) ε) d.symm)
  rw [← Lin.Map.preimage_comp, ← Lin.Map.mul_eq_comp, (N.commute U I).eq, Lin.Map.mul_eq_comp, Lin.Map.preimage_comp] at this
  rw [eq]
  exact r.2 (fun a n => (((sp a n κ ε _ (const_mem_integers k)).comap .snd).inf (.const (On.compl D Λ.disjoint.symm))).map .fst)
    (fun n => On.compl (D.preimage (on_kernelAt (ordinary Φ P.frame) (const_mem_integers (k * n)) ε)) d.symm) this

end Letter
end RankTwoForms.Integers.Gauss
