import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.TilingVector
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.LengthIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.GenericProduct

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule MulOpposite Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Summit.Diagonal.True (exists_eq_move)
open scoped ENNReal
variable (K F : Type) [OpField K] [OpField F] [Consts K F] {T : Set Site}

theorem lies_image {α : Type} [MulAction 𝔖 α] {x : α} (g : 𝔖) : Lies T x → Lies (g '' T) (g • x) := fun ⟨S, l, c, h⟩ => ⟨g '' S, Set.image_mono l, c.image _, fun k e => by
  simpa [mul_smul, inv_smul_eq_iff] using h (g⁻¹ * k * g) fun s m => by simp [e _ ⟨s, m, rfl⟩]⟩

theorem lies_of_move {α : Type} [MulAction 𝔖 α] [Nominal α] {x : α} {J : Site ↪ Site} (h : Lies (J '' T) (move J x)) : Lies T x := by
  obtain ⟨S, -, cS, x⟩ := (Nominal.lies x).exists_countable
  obtain ⟨V, sub, cV, h⟩ := h.exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend (cS.union (cV.preimage J.injective)) J.injective.injOn
  rw [move_eq J x (e · <| .inl ·), lies_smul_iff] at h
  exact h.mono fun s m => let ⟨t, i, k⟩ := sub m; g.injective ((e t (.inr (k ▸ m : J t ∈ V))).trans k) ▸ i

theorem move_apply {α A : Type} [MulAction 𝔖 α] [Nominal α] [Finite A] (J) (x : A → α) (a) : move J x a = move J (x a) := map_move J (· a) (fun _ _ => rfl) x

theorem infinite_diff (J : Site ↪ Site) (c : T.Countable) : (Set.range J \ T).Infinite := fun f =>
  Set.not_countable_univ (((f.countable.union c).preimage J.injective).mono fun s _ => by simp)

theorem exists_exchange {k Φ A : Type} [OpField k] [OpField Φ] [Finite A] (j : k →ₒ Φ) (swaps : j.toNHom.Serves) (φ : A → Φ) {W : Set Site} {J E : Site ↪ Site} (cT : T.Countable)
    (room : Set.range E ⊆ .range even) (off : T ⊆ .range J) (cW : W.Countable) (inW : W ⊆ E '' (Set.range J)ᶜ) : ∃ (g : 𝔖) (θ : k), (∀ s ∈ W, g s = s) ∧ IsUnit θ ∧ Lies (E '' (Set.range J)ᶜ)ᶜ θ ∧
      Lies (E '' Tᶜ) (g • φ) ∧ ∀ a, j θ * φ a = g • φ a * j θ := by
  obtain ⟨V, -, cV, lφ⟩ := (Nominal.lies φ).exists_countable
  have cF := cW.union (cV.mono (Set.inter_subset_left (t := E '' (Set.range J)ᶜ)))
  obtain ⟨g, fix, into⟩ := GaussianFoundations.Limit.exists_into (F := .range (J.trans E) \ E '' T) cF cV (by rw [Set.diff_diff]; exact infinite_diff _ ((cT.image _).union cF))
  obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.finite_range φ).countable
  obtain ⟨θ, unit, ⟨U, sub, cU, lθ⟩, conj⟩ := swaps g _ x cF fix
  obtain ⟨γ, keep, out⟩ := GaussianFoundations.Limit.exists_into (cV.union (cV.image g)) cU (infinite_diff odd (cV.union (cV.image g)))
  refine ⟨g, γ • θ, (fix · <| .inl ·), unit.map (MulSemiringAction.toRingHom 𝔖 k γ), (lies_image γ ⟨U, le_rfl, cU, lθ⟩).mono (out.trans ?_), (lies_image g lφ).mono (into.trans ?_), fun a => ?_⟩
  · rintro s (⟨u, v | v⟩ | o) e
    · exact sub u (.inr ⟨v, e⟩)
    · obtain k | ⟨⟨t, rfl⟩, -⟩ := into v
      exacts [sub u k.2, E.injective.mem_set_image.1 e ⟨t, rfl⟩]
    · exact disjoint_halves.notMem_of_mem_left (room (Set.image_subset_range _ _ e)) o
  · rintro s (⟨-, m⟩ | ⟨⟨t, rfl⟩, no⟩)
    exacts [Set.image_mono (Set.compl_subset_compl.2 off) (m.elim (inW ·) And.right), ⟨_, fun m => no ⟨_, m, rfl⟩, rfl⟩]
  obtain ⟨n, e⟩ := all ⟨a, rfl⟩
  have still {S} {ψ : A → Φ} (l : S ⊆ V ∪ g '' V) : Lies S ψ → γ • ψ a = ψ a := fun ⟨_, k, _, h⟩ => congrFun (h γ fun s m => keep s (l (k m))) a
  have := congrArg (γ • ·) (e ▸ conj n : j θ * φ a = g • φ a * j θ)
  simpa only [smul_mul', map_smul, still Set.subset_union_left lφ, show γ • g • φ a = _ from still Set.subset_union_right (lies_image g lφ), Pi.smul_apply] using this

structure Whole where
  (k Φ E U : Type)
  [ground : OpField k]
  [values : OpField Φ]
  [field : OpField E]
  [algebra : Algebra ℚ Φ]
  [consts : Consts Φ E]
  [serves : Serves Φ E]
  [group : AddCommGroup U]
  [module : Module Φᵐᵒᵖ U]
  ρ : E →+* Module.End Φᵐᵒᵖ U
  x : F →ₒ E
  j : K →ₒ Φ
  small : k →ₒ K
  x_emb (c) : x (emb K F c) = emb Φ E (j c)
  swaps : (j.comp small).toNHom.Serves
  sites : Site ↪ Site
  room : Set.range sites ⊆ .range even
  J : Site ↪ Site
  reach : Set F → Prop := fun _ => True

attribute [instance] Whole.ground Whole.values Whole.field Whole.algebra Whole.consts Whole.serves Whole.group Whole.module

structure Plain extends Whole K F where
  Γ : AddSubgroup U
  smul_mem {u} {c : k} : Lies (sites '' (Set.range (odd.trans J))ᶜ)ᶜ c → u ∈ Γ → op (j (small c)) • u ∈ Γ

variable {K F} in
def Whole.CommutesOff (S : Whole K F) (T : Set Site) (u : S.U) : Prop := ∀ c, Lies Tᶜ c → S.ρ (emb S.Φ S.E c) u = op (moveHom S.sites c) • u

variable {K F} in
theorem Whole.CommutesOff.mono {S : Whole K F} {u T'} (h : S.CommutesOff T u) (l : T ⊆ T') : S.CommutesOff T' u := fun c k => h c (k.mono (Set.compl_subset_compl.2 l))

namespace Plain
variable {K F} (S : Plain K F) {u : S.U}

def L : AddSubgroup S.U := S.Γ ⊓ .ofSub {u | ∃ T ⊆ Set.range (odd.trans S.J), T.Countable ∧ S.CommutesOff T u} ⟨0, ∅, by simp [Whole.CommutesOff]⟩ fun _ ⟨T, a, b, c⟩ _ ⟨T', a', b', c'⟩ =>
  ⟨T ∪ T', Set.union_subset a a', b.union b', fun z l => by simp [c.mono Set.subset_union_left z l, c'.mono Set.subset_union_right z l]⟩

theorem smul_mem_L {c : S.k} (off : Lies (S.sites '' (Set.range (odd.trans S.J))ᶜ)ᶜ c) : u ∈ S.L → op (S.j (S.small c)) • u ∈ S.L := fun ⟨m, T, a, b, on⟩ => by
  obtain ⟨V, sub, count, lies⟩ := ((S.j.comp S.small).lies_iff.2 off).exists_countable
  refine ⟨S.smul_mem off m, T ∪ S.sites ⁻¹' V, Set.union_subset a fun s m => not_not.1 fun k => sub m ⟨s, k, rfl⟩, b.union (count.preimage S.sites.injective), fun z l => ?_⟩
  rw [map_smul, on.mono Set.subset_union_left z l, smul_smul, smul_smul, ← op_mul, ← op_mul]
  exact congrArg (op · • u) ((lies_move S.sites l).apart lies (Set.disjoint_left.2 fun _ ⟨s, m, e⟩ k => m (.inr (by simpa [e])))).commute.eq

theorem on_const {u c} (h : S.CommutesOff T u) (l : Lies (S.J ⁻¹' T)ᶜ c) : S.ρ (S.x (move S.J (emb K F c))) u = op (moveHom S.sites (S.j (move S.J c))) • u := by
  rw [← Diagonal.True.hom_move, S.x_emb]; exact h _ (S.j.lies_iff.2 ((lies_move _ l).mono (Set.image_subset_iff.2 le_rfl)))

abbrev bimodule : Bimodule K F where
  k := S.k
  Φ := S.Φ
  U := S.U
  x := S.ρ.comp (S.x.toRingHom.comp (moveHom S.J))
  j := (moveHom S.sites).comp (S.j.toRingHom.comp (moveHom S.J))
  small := S.small
  hull Λ A := excess S.Φ Λ (S.x '' A) ∅
  L := S.L
  even c := fun ⟨_, _, a, _, on⟩ => S.on_const on ((lies_ev c).mono fun _ m k => let ⟨t, e⟩ := a k; disjoint_halves.notMem_of_mem_left m ⟨t, S.J.injective e⟩)
  odd := fun ⟨_, T, _, count, on⟩ => ⟨_, count.preimage (odd.trans S.J).injective, fun c l => S.on_const on ((lies_move odd l).mono (Set.image_subset_iff.2 le_rfl))⟩
  smul_mem c m := by
    simpa [Diagonal.True.hom_move] using S.smul_mem_L (c := move S.sites (move S.J (od c))) ((lies_move S.sites (lies_move S.J (lies_range_odd_oddEmbedding c))).mono
      (by rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩; simp)) m

theorem le_Rk_map (count : T.Countable) {V : Set S.U} (fin : V.Finite) (on : ∀ u ∈ V, S.CommutesOff T u) {f : S.E} (off : Lies Tᶜ f) :
    .ofReal ‖f‖ * Rk (span S.Φᵐᵒᵖ V) ⊥ ≤ Rk ((span S.Φᵐᵒᵖ V).map (S.ρ f)) ⊥ := by
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite T (count.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  obtain ⟨J, eq⟩ : ∃ J : Site ↪ Site, .range J = Tᶜ := ⟨e.toEmbedding.trans (.subtype _), (e.surjective.range_comp _).trans Subtype.range_coe⟩
  obtain ⟨f, rfl⟩ := exists_eq_move (eq ▸ off)
  obtain ⟨c, l, unit⟩ := exists_isUnit_add S.Φ f
  let ρ := S.ρ.comp (moveHom J)
  have ne := Rk_ne_top (fg_span (R := S.Φᵐᵒᵖ) fin) ⊥
  have := gauge_corner (G := Rk) (ρ.comp (emb S.Φ S.E).toRingHom) (fun c => (span_le (p := comap _ _)).2 fun u m => mem_comap.2 <| Set.mem_of_eq_of_mem
    ((congrArg (S.ρ · u) (Diagonal.True.hom_move (emb S.Φ S.E) J c).symm).trans (on u m _ ((lies_move J (OpField.lies c)).mono (by simp [eq])))) (Submodule.smul_mem _ _ (subset_span m))) (by simp) ne c
  have key := (Rk.map_eq ((Module.End.isUnit_iff _).1 (unit.map ρ)).1 (span S.Φᵐᵒᵖ V) ⊥).ge
  rw [Submodule.map_bot, map_add] at key
  replace key := key.trans ((Rk.mono_left (map_add_le ..)).trans ((Rk.sup_le_add ..).trans (add_le_add le_rfl this.le)))
  refine (ENNReal.add_le_add_iff_right (by finiteness)).1 (le_trans ?_ key)
  rw [← add_mul, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith [show ‖move J f‖ = _ from norm_hom (moveHom J) f]))

theorem low {n : ℕ} (u : Fin n → S.L) {Y : Set F} (fin : Y.Finite) (scalar : ∀ c ∈ Y, Blur.True.IsScalar c) {r : ℝ} (pos : 0 ≤ r)
    (le : .ofReal r ≤ Rk (span S.Φᵐᵒᵖ (Set.image2 (fun c i => S.ρ (S.x c) (u i)) Y .univ)) ⊥) : S.bimodule.Low Y r := by
  refine ⟨n, fun A _ Z Λ δ p l => ?_⟩
  choose T sub count on using fun i => (u i).2.2
  let b (a : A) := move S.J (ev (S.x a))
  have lb : Lies (Set.range (odd.trans S.J))ᶜ b := lies_pi.2 fun a => (lies_move S.J (lies_ev _)).mono <| by
    rintro _ ⟨_, m, rfl⟩ ⟨t, e⟩; exact disjoint_halves.notMem_of_mem_left m ⟨t, S.J.injective e⟩
  obtain ⟨φ, mem, big⟩ := Free.exists_large (moveHom S.sites <| b ·) Z p l
  obtain ⟨W, inW, cW, ls⟩ := lies_move S.sites lb
  obtain ⟨g, θ, fix, unit, off, lies, conj⟩ := exists_exchange _ S.swaps φ (Set.countable_iUnion count) S.room (Set.iUnion_subset sub) cW inW
  obtain ⟨ψ, eψ⟩ := exists_eq_move (lies.mono (Set.image_subset_range ..))
  have val (a) : g • φ a = moveHom S.sites (ψ a) := (congrFun eψ a).symm.trans (move_apply ..)
  have still (a) : g • moveHom S.sites (b a) = moveHom S.sites (b a) := by simpa [move_apply] using! congrFun (ls g fix) a
  let f := ∑ a : A, b a * emb S.Φ S.E (ψ a)
  have rank : ‖Free.comb (moveHom S.sites <| b ·) φ‖ = ‖f‖ := by
    rw [← rank_smul g, ← norm_hom (moveHom S.sites) f]; congr 1
    simp only [Free.comb_apply, f, map_sum, Finset.smul_sum, smul_eq, unop_op, smul_mul', still, ← map_smul, val, map_mul]
    simp only [moveHom_apply, Diagonal.True.hom_move]
  have fresh : Lies (⋃ i, T i)ᶜ f := (lies_prod.2 ⟨lb.mono (Set.compl_subset_compl.2 (Set.iUnion_subset sub)), lies_of_move (eψ ▸ lies)⟩).of fun γ e => by
    simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at e
    simp only [f, Finset.smul_sum, smul_mul', ← map_smul, e.1, e.2]
  have comm {c} (m : c ∈ Y) (z v) : S.ρ (S.x c) (S.ρ z v) = S.ρ z (S.ρ (S.x c) v) := DFunLike.congr_fun ((((scalar c m).map S.x).commute z).map S.ρ).eq v
  have key := S.le_Rk_map (Set.countable_iUnion count) (fin.image2 (fun c i => S.ρ (S.x c) (u i)) Set.finite_univ) (Set.forall_mem_image2.2 fun c m i _ z l => by
    rw [← comm m, (on i).mono (Set.subset_iUnion ..) z l, map_smul]) fresh
  refine ⟨fun i => ⟨_, S.smul_mem_L off (u i).2⟩, le_trans ?_ (key.trans (Rk.mono_left (map_le_iff_le_comap.2 (span_le.2 (Set.image2_subset_iff.2 fun c m i _ => ?_)))))⟩
  · rw [ENNReal.ofReal_mul' pos]; gcongr
    have e (J) {N : Set S.E} (h : N.Finite) : excess S.Φ Λ (moveHom J '' N) ∅ = excess S.Φ Λ N ∅ := (exists_move_on J h.countable).elim fun g e => by
      rw [← excess_copy g N ∅, Set.image_empty]; exact congrArg (excess _ _ · _) (Set.image_congr e)
    rw [rank, show Set.range (moveHom S.sites <| b ·) = moveHom S.sites '' (moveHom S.J '' (moveHom even '' (S.x '' A))) by
      simp only [Set.image_image]; exact (Set.image_eq_range (fun a => move S.sites (move S.J (ev (S.x a)))) A).symm, e _ (Set.toFinite _), e _ (Set.toFinite _), e _ (Set.toFinite _)] at big
    exact sub_le_iff_le_add'.2 big
  refine (smul_mem_iff_of_isUnit _ (unit.map (S.j.comp S.small)).op).1 (mem_iSup_of_mem c (mem_iSup_of_mem m (mem_iSup_of_mem i ⟨_, ⟨φ, mem, rfl⟩, ?_⟩)))
  have : S.bimodule.comb A (op (S.j (S.small θ)) • (u i).1) φ = op (S.j (S.small θ)) • S.ρ f (u i) := by
    simp only [Bimodule.comb_apply, f, map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Module.End.mul_apply, (on i).mono (Set.subset_iUnion ..) _ ((lies_of_move (eψ ▸ lies)).apply a), map_smul, map_smul, smul_smul, smul_smul, ← op_mul, ← op_mul, ← val,
      show b a = S.x (move S.J (ev a.1)) by rw [Diagonal.True.hom_move, map_ev]]
    exact congrArg (op · • _) (conj a)
  have fixed (J) : move J c = c := (exists_move_eq J c).elim fun γ e => e.trans ((scalar c m).2 γ)
  refine (congrArg₂ (fun a v => S.ρ (S.x a) v) ((congrArg (move S.J) (fixed even)).trans (fixed S.J)) this).trans ?_
  rw [map_smul, comm m]; exact ((S.ρ f).map_smul ..).symm
end Plain
end FormsAsCovers.Summit.Robustness.Bridge
