import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ProductCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.OffRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.LatticeQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ApproximateSectionLimits

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram RamanujanBound.Axes Filter Topology Tests.Filtration Robustness Robustness.Link Finset
open GaussianFoundations.Laurent (UltraPower)
open GenericFibreTheory.Rational (toQuot)
open Summit.Model (dim)
open Summit.Model.Over (IsOver Kernels mem_step)
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths)
open Transport (IsAmple)
open Diagonal.PartialClassEmbedding (ground groundMap ground_mem)
open Robustness.Values (Bed Hall)
open Robustness.Covers (Cvx)
open Summit.Model.Over (mul)
open Compare (RespectsRatios Deck LiesOn)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b g p : Deg H} {M : Y.Mod H}

theorem exists_rooted (Γ : Bed H (copier Y)) {ι} (of : Γ.R.IsRowMatrixModel M ι) : ∃ (Δ : Bed H (rooted Y)) (ι' : ∀ a, M.obj a →ₗ[Y.Cᵐᵒᵖ] Fin (Δ.n a) → Y.C),
    (∀ ⦃a S U⦄, LiesOn S (.map (ι a) U) → LiesOn S (.map (ι' a) U)) ∧ Δ.R.IsRowMatrixModel ((groundMap Y H).res M) ι' ∧
    ∀ a, Δ.R.dim a = Γ.R.dim a ∧ ∀ ⦃v ω⦄, Hall Γ.R a v ω → Hall Δ.R a v ω := by
  let R : Weak.Rows Y.C Γ.G Γ.n X.self.all.sec := ⟨fun a b s => Γ.R.act a b (ground Y s), fun m n => by rw [map_add, Γ.R.add (ground_mem Y m) (ground_mem Y n)],
    fun g m n => by rw [map_mul, Γ.R.mul g (ground_mem Y m) (ground_mem Y n)], fun _ => Γ.R.off _, X.self.all.one_mem_sub⟩
  have one a : R.act a a 1 = Γ.R.act a a 1 := congrArg (Γ.R.act a a) (ground Y).map_one
  have hall a ⦃v ω⦄ (h : Hall Γ.R a v ω) : Hall R a v ω := ⟨fun s m u => by rw [Weak.Rows.dim, one]; exact h.unit _ (ground_mem Y m) (u.map _), h.large.mono fun _ h ι _ s fixed Ξ Z Λ ρ m p l => by
    replace fixed := fixed.spread (Z := X.self) (Y := Y) Y.change fun _ => rfl
    have := h (s := (ground Y <| s ·)) fixed Ξ (ground_mem Y <| m ·) p l
    simp only [Diagonal.PartialClassEmbedding.fn_ground] at this
    rwa [one, ← (rooted Y).change.excess _ (Set.finite_range _) Λ p, ← Set.range_comp]⟩
  refine ⟨⟨R, fun g m => (congrArg _ (funext fun _ => map_smul (UltraPower.map _ Y.change.hom) g _)).trans (Γ.smul g (ground_mem Y m)), fun a c => ?_,
    fun a g ω p => (Γ.hall g ω p).imp fun _ => .imp_right fun k x i θ j => hall _ (k x i θ j), Γ.good⟩, ι, fun _ _ _ => id,
    ⟨fun g => (one _).symm ▸ of.shows g, fun p q m v => (of.comm p q (ground_mem Y m) v).trans congr(ι _ ($(((groundMap Y H).res_act M m).symm) v))⟩, fun a => ⟨congrArg Mx.rk (one a), hall a⟩⟩
  refine .trans (congrArg (Γ.R.act a a) (funext fun n => (eachTerm Y.change).const (c n))) ((Γ.const a _).trans ?_)
  exact congrArg₂ (Grand.Variety.ev · • ·) (UltraPower.map_mk (eachTerm Y.change).j c).symm (one a).symm

theorem res_mul {s} (m : s ∈ X.self.all.sec ↑(b - a)) : ((groundMap Y H).res M).act a b (X.self.all.of (b - a) s) = mul M a b (ground Y s) := (groundMap Y H).res_act M m

theorem respects_ratio_res {θ δ f U V} (h : RespectsRatios (M := M) (a := a) (b := b) p θ δ (Transport.ground Y f) U V) :
    RespectsRatios (M := (groundMap Y H).res M) (a := a) (b := b) p θ δ (Transport.ground X.self f) U V := fun c σ q r => by
  rw [res_mul r.den, res_mul (sub_add_sub_cancel b a c ▸ r.num)]
  refine h ⟨r.1, r.2, ground_mem Y r.den, ground_mem Y r.num, ?_, ?_⟩ <;> simp only [Diagonal.PartialClassEmbedding.fn_ground]
  · exact r.rank.trans (Grand.Variety.norm_hom (Diagonal.PartialClassEmbedding.groundFn Y).toRingHom _).ge
  rw [← Covers.groundFn_embed, ← map_mul, ← map_sub]; exact (Grand.Variety.norm_hom (Diagonal.PartialClassEmbedding.groundFn Y).toRingHom _).trans_le r.near

theorem exists_axes (am : IsAmple (X.self.all.rich H) p) (Y : X.Over) : ∃ w y, Products.Lat.Divides Y (y : Fin (d + 1) → _) p (d • p.1) ∧
    ∀ (M : Y.Mod H) [HasLengths ((groundMap Y H).res M)] a, .ofReal (Products.Rough.submoduleKoszulLength (Values.axesOf am w).cen p (⊤ : Products.GradedSubmodules ((groundMap Y H).res M)) a) = rowKoszulLength M y p a := by
  obtain ⟨y, chart, old⟩ := Diagonal.PartialClassEmbedding.exists_ground Y (show Cvx p from am.nef)
  choose _ z mem e using old
  refine ⟨fun i => ⟨z i, Subring.mem_center_iff.2 fun t => (UltraPower.map _ Y.change.hom).injective.comp_left (by
    change ground Y _ = ground Y _; rw [map_mul, map_mul, e, Subring.mem_center_iff.1 (y i).2])⟩, y, Products.Spans.divides_of_isChart _ chart, fun M _ a => (kos_eq (Values.axesOf am _) a).symm.trans ?_⟩
  refine congrArg (fun D : Module.End _ _ => Rk D.ker D.range) (LinearMap.ext fun v => funext fun U =>
    (Products.Whole.diff_apply ..).trans (.trans (sum_congr rfl fun j o => congrArg _ ?_) (Products.Whole.diff_apply (M := M) ..).symm))
  have key {a b} (k : b - a = p) : ((groundMap Y H).res M).act a b (X.self.all.of p (z j)) = M.act a b (Y.all.of p (y j)) := by subst k; rw [res_mul (mem j), e]
  exact congr($(key (a := a + #(U.erase j) • p) (b := a + #U • p) (by rw [← card_erase_add_one o]; module)) (v (U.erase j)))

theorem mem_gen_res (cv : Cvx g) : ∀ (n : ℕ) {b s}, a + n • g = b → s ∈ Y.all.sec ↑(b - (a - d • g)) → ∀ v,
    mul M (a - d • g) b s v ∈ (Products.GradedSubmodules.gen (M := (groundMap Y H).res M) (a := a) ⊤).1 b
  | 0, b, s, e, _, v => by
    obtain rfl : a = b := by simpa using e
    exact Set.mem_of_eq_of_mem (by rw [GrMod.act_one]; rfl) (Compare.mem_gen (M := (groundMap Y H).res M) (s := 1) (by simpa using SetLike.one_mem_graded _) (mul M _ a s v))
  | n + 1, _, s, rfl, m, v => by
    obtain ⟨y, chart, old⟩ := Diagonal.PartialClassEmbedding.exists_ground Y cv
    choose _ z mem e using old
    obtain ⟨t, k, rfl⟩ := (Products.Spans.divides_of_isChart _ chart).2 (cv.smul n.cast_nonneg) s (Y.sec_le (le_of_eq (by push_cast; module)) m)
    replace k i : t i ∈ Y.all.sec ↑(a + n • g - (a - d • g)) := Y.sec_le (le_of_eq (by push_cast; module)) (k i)
    replace mem i : z i ∈ X.self.all.sec ↑(a + (n + 1) • g - (a + n • g)) := X.self.sec_le (le_of_eq (by push_cast; module)) (mem i)
    simp only [← e]
    rw [Summit.Model.Over.mul, of_sum fun i _ => Y.all.mul_mem_sub (k i) (ground_mem Y (mem i))]
    refine Set.mem_of_eq_of_mem (map_sum (AddMonoidHom.mk' (M.act (a - d • g) (a + (n + 1) • g) · v) fun _ _ => by rw [map_add]; rfl) ..) ?_
    exact sum_mem fun i _ => Set.mem_of_eq_of_mem ((Summit.Model.Over.mul_mul (k i) (ground_mem Y (mem i)) v).symm.trans congr($((res_mul (M := M) (mem i)).symm) _))
      ((Products.GradedSubmodules.gen (M := (groundMap Y H).res M) (a := a) ⊤).2 _ _ _ (mem_gen_res cv n rfl (k i) v))

theorem scalars_onto (reg : Summit.Model.Over.IsRegular M) (am : IsAmple (Y.all.rich H) g) (low : Cvx (a - d • g)) : ∀ (n : ℕ) {b}, a + n • g = b →
    ⨆ (x : Subring.center Y.Ring) (_ : x.1 ∈ Y.all.sec ↑(b - a)), (mul M a b x).hom.range = ⊤
  | 0, b, e => by
    obtain rfl : a = b := by simpa using e
    exact top_unique (le_iSup₂_of_le 1 (Y.all.one_mem_sub a) fun v _ => ⟨v, by simp [Summit.Model.Over.mul, of_one, M.act_one]⟩)
  | n + 1, _, rfl => by
    obtain ⟨y, chart, mem, -⟩ := Y.all.params am.nef
    have := Transport.Same.refl (𝔸 := Y.all.axes H)
    have good (k : ℕ) : (Transport.axesOf am y).Good M (a - d • g + n • g + k • g) := FormsAsCovers.Language.good_of_noZero (Transport.noZero_axesOf am chart)
      (fun i => am.pow_mem (Y.all.rich H).mem (of_mem ..)) (reg _ ((low.add (Products.Rough.convex_nsmul am.nef n)).add (Products.Rough.convex_nsmul am.nef k)))
    refine top_unique fun v _ => (Summit.Model.good_iff_exact.1 good 0).onto (b := a + n • g) (c := a + (n + 1) • g) (by dsimp only [Transport.axesOf, IsAmple.axesOf]; module)
      (by dsimp only [Transport.axesOf, IsAmple.axesOf]; module) 
      (⨆ (x : Subring.center Y.Ring) (_ : x.1 ∈ Y.all.sec ↑(a + (n + 1) • g - a)), (mul M a (a + (n + 1) • g) x).hom.range).toAddSubgroup (fun i w => ?_) v
    have e : a + (n + 1) • g - (a + n • g) = g := by module
    refine ((scalars_onto reg am low n rfl).ge.trans (iSup₂_le fun x m => ?_) : _ ≤ Submodule.comap (M.act (a + n • g) (a + (n + 1) • g) (Y.all.of g (y i))).hom
      (⨆ (x : Subring.center Y.Ring) (_ : x.1 ∈ Y.all.sec ↑(a + (n + 1) • g - a)), (mul M a (a + (n + 1) • g) x).hom.range)) (Submodule.mem_top (x := w))
    rintro _ ⟨u, rfl⟩
    have k : (y i).1 ∈ Y.all.sec ↑(a + (n + 1) • g - (a + n • g)) := e.symm ▸ mem i
    exact Submodule.mem_iSup_of_mem (y i * x) (Submodule.mem_iSup_of_mem (Y.all.mul_mem_sub m k) ⟨u, (Summit.Model.Over.mul_mul m k u).symm.trans (by rw [Summit.Model.Over.mul, e])⟩)

variable (d) in
theorem exists_free_deck [NeZero d] (L : ℕ) (B : ℝ) {η : ℝ} (pos : 0 < η) : ∃ u ∈ Set.Ioc (0 : ℝ) 1, ∃ m > 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H}
    [Fact (X.IsBig H.1)] {M : Y.Mod H} {p : Deg H} {Δ}, IsAmple (Y.all.rich H) p → (∃ δ > (0 : ℝ), δ • H.1 ≤ p.1) → (∀ K, ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ HasModulus M p K ω) →
    (∀ a, Cvx a → IsOver M a) → (∀ a v, Cvx v → Kernels M a v 0) → (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, dim M (x • p + p) ≤ B) → Set.Countable Δ → ∀ w,
    ∃ T : Deck (𝕋 := rooted Y) L p (u • p - p) η m Δ (Products.Rough.twist (Products.GradedSubmodules.map (𝟙 ((groundMap Y H).res M)) (Products.GradedSubmodules.gen (a := p) ⊤)) p), T.w = w ∧
      ∀ ⦃a U⦄ (J : GaussianFoundations.Site ↪ GaussianFoundations.Site), Weak.ample H a →
      (∀ c : ℕ → _, ∀ v ∈ U, mul M (a + p) (a + p) (Y.const (move J <| c ·)) v ∈ U) → LiesOn (GaussianFoundations.TestsBoundedBy.even '' .range J)ᶜ (Values.fwd (T.Z.row a) U) := by
  obtain ⟨ω, ω0, main⟩ := Compare.exists_deck d L B pos
  obtain ⟨θ, ⟨m, m0, main⟩, θ0, θ1⟩ := (main.and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨θ / 2, ⟨half_pos θ0, by linarith only [θ1]⟩, m, m0, fun {P _ X Y H} _ M p Δ am eff thick plain free size count w => ?_⟩
  obtain ⟨Γ₀, ι, G, old, bed⟩ := exists_freeCoverSubspace_of_convex_rows am thick plain
  obtain ⟨Γ, _, same, of, root⟩ := exists_rooted Γ₀ old
  obtain ⟨T, e, lies⟩ := main Γ (e := p) (p := p) (Γ.good am) am.nef am eff (fun x i => by
    obtain ⟨e, hall⟩ := bed (show Weak.ample H (x • p + p) from (am.smul (one_half_pos.trans_le i.1)).add am.nef)
    exact ⟨((root _).1.trans e).trans_le (size x i), (root _).2 (hall (v := θ • p) (am.smul θ0).nef ((free _ (θ • p) (am.smul θ0).nef).mono ω0.le))⟩) (𝟙 _) of count w
  refine ⟨T, e, fun a U J g k => lies (Set.subset_compl_comm.1 ((Set.image_subset_range ..).trans Grand.Variety.disjoint_halves.subset_compl_right)) (same (Values.liesOn_of_keeps J ?_))⟩
  rintro c _ ⟨v, i, rfl⟩
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective _ c
  have good := Γ₀.good ((Weak.ample H).add g (show Cvx p from am.nef))
  refine ⟨_, k c v i, (old.comm good good (Summit.Model.Over.const_mem_sub ..) v).symm.trans ?_⟩
  rw [Γ₀.const, Matrix.smul_mulVec, (old.shows good).fix]
  exact congrArg (Grand.Variety.ev · • ι _ v) (((map_move J (UltraPower.mk _) (fun _ _ => (UltraPower.smul_mk ..).symm) c).symm.trans
    (congrArg _ (funext fun n => map_move J (fun s : ℕ → _ => s n) (fun _ _ => rfl) c))).symm)

end FormsAsCovers.Summit.Prime.StrongRankDescent
