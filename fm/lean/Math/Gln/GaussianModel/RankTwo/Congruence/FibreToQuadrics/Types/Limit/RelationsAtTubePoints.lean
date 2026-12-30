import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Limit.RankOneSource
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Limit.DirectSumPieces
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Limit.QuadricsAsLimit
import Gln.GaussianModel.RankTwo.Descent.Modules.SmallerDepth

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Heights.Complete ValuedField Filter Topology Lin.Sub RankTwoForms.Congruence.Limit

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {T T' : Set Site} {η ρ θ δ : ℝ}

section
variable {J ι : Type} [Finite ι] {L : J → Lin} [∀ j, Ranked (L j)] {X Y : ∀ j, (L j).Sub ι}
private theorem bdd_rk : Bdd fun j => rk (X j) := ⟨_, fun _ => (abs_of_nonneg (rk_nonneg _)).trans_le (rk_le_card _)⟩
private theorem bdd_excess₂ : Bdd fun j => exc (X j) (Y j) := (bdd_rk (X := fun j => X j ⊔ Y j)).sub bdd_rk
private theorem bdd_dist : Bdd fun j => dist (X j) (Y j) := by simpa only [dist_eq_excess_add_excess] using (bdd_excess₂ (X := X) (Y := Y)).add (bdd_excess₂ (X := Y) (Y := X))
end

namespace Limit.Piece
variable {N : Normal S T} (X : Piece N T' η)

abbrev sites : Set Site := ⋃ a, X.p a '' S.sites
abbrev rank : ℝ := 1 / 2 ^ Fintype.card X.α
abbrev share : ℝ := exc (S.const.incl X.C) ((productKer X.p X.m S.member).pow X.ι)

theorem gauss (sub : T ⊆ T') {K k : Lin} [Tensor K] [ValuedField K] [Tensor k] (x : Galois.Point K k) {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {γ}
    (gen : Q.IsGeneric γ) {A : Q.P → k.Sub Unit} {J} (a : ∀ z, On T (A z)) (r : ∀ z, 1 - rk (A z) ≤ ρ) (j : On X.sitesᶜ J) (p : 0 ≤ ρ) :
    (γ fun z => exc (map X.e J ⊔ x (f X.C)) ((A z ⊔ productKer X.p X.m fun m => x (Q.value z m)).pow X.ι)) ≤
      (γ fun z => exc J (A z ⊔ x (N.eval f (Q.value z)))) * X.rank + ρ * (η * X.rank + X.share) := by
  have := gen.isMean
  have const {ι : Type} [Finite ι] (C : S.const.lin.Sub ι) : Tracks γ.ae (fun _ => f.compPartialFieldEmb S.const.toLin) Q.value S.member (fun _ => f C) (S.const.incl C) := by
    simpa using Tracks.const (l := γ.ae) (j := fun _ => f.compPartialFieldEmb S.const.toLin) (B := Q.value) (A := S.member) (S.const.incl_mem C)
  have prod : Tracks γ.ae (fun _ => f.compPartialFieldEmb S.const.toLin) Q.value S.member (fun z => productKer X.p X.m (Q.value z)) (productKer X.p X.m S.member) := by
    unfold productKer
    induction (Finset.univ : Finset X.α) using Finset.cons_induction with
    | empty => simpa using const (⊥ : S.const.lin.Sub Unit)
    | cons a s n ih => simpa only [Finset.sup_cons] using ((Tracks.gen _).copy _).sup ih
  have pow : Tracks γ.ae (fun _ => f.compPartialFieldEmb S.const.toLin) Q.value S.member (fun z => (productKer X.p X.m (Q.value z)).pow X.ι) ((productKer X.p X.m S.member).pow _) := by
    convert (Tracks.sigma fun _ : X.ι => prod).comap (.pull Sigma.fst) using 1 <;> ext <;> simp
  grw [← X.near, share, ← one_mul (dist _ _), ← one_mul (exc (S.const.incl _) _), ← Weight.IsMean.mass_eq (w := γ),
    ← γ.eq_of_tendsto (gen.type_const.tendsto_excess (const X.C) pow), Normal.fn, Normal.eval,
    ← γ.eq_of_tendsto (gen.type_const.tendsto_dist (((Tracks.sigma fun a => (Tracks.gen (N.m a)).copy (N.p a)).preimage (const N.C)).sup prod) (((const X.C).sup pow).comap X.e)),
    ← γ.map_add, ← γ.const_mul, ← γ.mul_const, ← γ.map_add]
  refine γ.mono' (by fun_prop) (by fun_prop) fun z => ?_
  rw [rank, ← rk_productKer (m := X.m) X.disjoint (Q.on_value z) (Q.rk_value z), ← point_productKer X.disjoint (Q.on_value z) x fun a b =>
    x.map_sup_of_indep (On.indep a b disjoint_compl_right)]
  exact excess_piece_le x X.e (a z) (Limit.on_eval N f (Q.on_value z)) (f.on X.on_C) (X.off.mono_left sub) (on_productKer (Q.on_value z)) j (X.on_eval f (Q.on_value z)) (r z)

end Limit.Piece

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {ℋ : Huge L S} {φ : Lattices.Lat → ℝ} {𝒦 : Kinds φ}
  {y : ℕ → Frame ℋ.K ℋ.Q.P × ℋ.K.Mod Unit} {Y : Coordinate W} {R : S.Realises Y} {P : Arithmetic.Path W} {B : P.Chosen R (Canonical R)} {v : ℝ} {Q : Type}
  {E : BoundedBasesWithSubsystem ℋ 𝒦 y v} {𝒜 : Along ℋ 𝒦 y B} {𝒯 : Tubes P.toFar Y.toRules Q} {V 𝒱} (lim : 𝒯.IsLimit B V 𝒱)

include R in
theorem Tubes.on_mirrored (i z m) : On S.sites (𝒯.mirrored i P.ξ z m) := R.sites_eq ▸ 𝒯.on_value ..

include lim in
theorem Tubes.IsLimit.values (m) : 𝒱.Values (S.member m) fun i z => 𝒯.mirrored i P.ξ z m := by
  refine 𝒱.stages.value.congr (by simpa using 𝒱.values_member 1 m) (tendsto_inMean ?_ bdd_dist)
  rw [lim.filter]
  refine tendsto_depths (v := 0) ((eventually_gt_atTop 0).mono fun θ p => (lim.near m p).congr fun i => ?_) tendsto_const_nhds
  exact Weight.congr _ fun z => by rw [sub_zero, abs_dist, ← distMod_eq_dist _ _ (by simpa), mul_one]

include lim in
theorem Tubes.IsLimit.values_product {α : Type} [Fintype α] {p : α → _} (d : Pairwise fun a b => Disjoint ((p a : Equiv.Perm Site) '' S.sites) (p b '' S.sites)) (m) :
    𝒱.Values (productKer p m S.member) fun i z => productKer p m (𝒯.mirrored i P.ξ z) := by
  have : 𝒱.stages.value.Rep (productKer p m S.member) fun x => productKer p m fun m => redMod x.1.1 (𝒯.mirrored x.1.2 P.ξ x.2 m) := by
    unfold productKer
    induction (Finset.univ : Finset α) using Finset.cons_induction with
    | empty => exact 𝒱.stages.value.bot
    | cons a s n ih => simpa only [Finset.sup_cons] using 𝒱.stages.value.sup (𝒱.stages.value.perm _ (lim.values _)) ih
  refine 𝒱.stages.value.congr this (tendsto_const_nhds.congr' ((tendsto_fst_inMean.eventually 𝒱.pos).mono fun x q => ?_))
  exact (dist_eq_zero.2 (point_productKer d (𝒯.on_mirrored (R := R) _ _) _ fun a b => (redMod_indep q a b).2).symm).symm

theorem Along.n_pos (𝒜 : Along ℋ 𝒦 y B) : ∀ᶠ i in P.𝒰, 0 < 𝒜.n i :=
  (𝒜.tendsto_unit.eventually_const_lt 𝒜.pos).mono fun i h => Nat.pos_of_ne_zero fun e => by simp [e] at h

namespace BoundedBasesWithSubsystem.Carried
variable (𝒞 : E.Carried 𝒜 𝒯)

theorem rank_pos (𝒞 : E.Carried 𝒜 𝒯) (i) : 0 < 𝒜.rank i := (𝒞.valid _).rank_pos

structure Sources (T : Set Site) where
  s (i) : Source (𝒞.point i) (𝒜.n i)
  countable : T.Countable
  subset : 𝒞.sites ⊆ T
  lies (i) : (s i).Lies T
  on_gauss (k z) : On T (E.kernel k z)
  onto : ∀ᶠ i in P.𝒰, (s i).Onto (𝒞.sub (𝒜.k i)) (𝒞.lattice i) ∧ Lies T (𝒞.lattice i)

namespace Sources
variable {𝒞} (𝒮 : 𝒞.Sources T)

include 𝒮 in
theorem on_kernel (i z) : On T (𝒞.kernel i z) := On.mono (𝒞.on_kernel i z) 𝒮.subset

abbrev g (i) : E.K.Res.Map Unit (Fin (𝒜.n i)) := 𝒞.field.incl.onMap (𝒮.s i).g

theorem on_g (i) : On T (𝒮.g i).graph := by rw [← Hom.map_graph]; exact 𝒞.field.incl.on (𝒮.lies i).g

abbrev ker (i) (z : Lattices.G × Q) : (𝒯.K i).Sub Unit := (𝒮.s i).G.preimage ((𝒞.kernel i z).pow _)

theorem on_ker (i z) : On T (𝒮.ker i z) := Class.relPreimage _ (𝒮.lies i).G (Class.pow _ (𝒮.on_kernel i z))

def target : Target 𝒯.K (fun _ => Lattices.G × Q) T where
  N _ := ⊤
  r i := (𝒜.n i + 1 / (P.p i : ℕ)) * 𝒜.rank i
  ker i z := if 1 - rk (𝒮.ker i z) ≤ (𝒜.n i + 1 / (P.p i : ℕ)) * 𝒜.rank i then 𝒮.ker i z else ⊤
  pos i := by have := 𝒞.rank_pos i; have := (P.p i).2.pos; positivity
  le _ _ := le_top
  rank i z := by
    have := 𝒞.rank_pos i
    split_ifs with h; exacts [by simpa using h, by rw [sub_self]; positivity]
  flat _ := flat_of_tensor _
  flat_ker _ _ := flat_of_tensor _
  countable := 𝒮.countable
  on _ := Class.top _
  on_ker i z := by split_ifs; exacts [𝒮.on_ker i z, Class.top _]

theorem ker_le (i z) : 𝒮.ker i z ≤ 𝒮.target.ker i z := by simp only [target]; split_ifs <;> simp

theorem lt_r (i) : 𝒜.n i * 𝒜.rank i < 𝒮.target.r i := mul_lt_mul_of_pos_right (by simpa using (P.p i).2.pos) (𝒞.rank_pos i)

theorem r_le : ∀ᶠ i in P.𝒰, 𝒮.target.r i ≤ 2 * (𝒜.n i * 𝒜.rank i) := 𝒜.n_pos.mono fun i n => by
  have := 𝒞.rank_pos i
  rw [← mul_assoc, two_mul]; unfold target; dsimp only; gcongr
  exact (div_le_one_of_le₀ (mod_cast (P.p i).2.pos) (by positivity)).trans (mod_cast n)

theorem ae_rank : ∀ᶠ i in P.𝒰, ∀ᶠ z in (𝒯.w i).ae, 1 - rk (𝒮.ker i z) ≤ 𝒮.target.r i := by
  filter_upwards [𝒮.onto, 𝒞.rank] with i o r
  have : HasLim (𝒞.kernel i) := .of_on 𝒞.countable (𝒞.on_kernel i)
  refine (((Samp.hasRank_iff_tendsto.1 r).const_mul _).eventually_le_const (𝒮.lt_r i)).mono fun z h => le_trans ?_ h
  rw [o.1.rank, Samp.rank_sampledSystem]; gcongr; exact le_top

theorem shares {D} (t : Retraction 𝒞.field.incl D) (apart : Disjoint T D) {T₁} {N : Normal S T₁} (X : Piece N T' η) (sub : T ⊆ T') (sub' : D ⊆ T') {ζ : ℝ} (z : 0 < ζ) : ∀ᶠ i in P.𝒰,
    (1 - ζ) * (𝒜.n i * 𝒜.rank i) ≤ (𝒯.w i fun z => 1 - rk (𝒮.ker i z)) ∧ ∀ J, On Dᶜ J → ∀ θ > 0,
    (𝒯.w i fun z => excMod θ (turn (𝒮.s i).β.graph (𝒞.point i (t J))) ((𝒮.ker i z ⊔ productKer X.p X.m (𝒯.mirrored i P.ξ z)).pow X.ι)) ≤
      (ℋ.surface.g fun z => exc J (((𝒮.g i).preimage ((red (E.kernel (𝒜.k i) z)).pow _) ⊔
        productKer X.p X.m fun m => red (E.emb (((ℋ.Q.turn 𝒜.t).near (𝒜.s i)).value z m))).pow X.ι)) + Nat.card X.ι * 𝒜.n i * (ζ * 𝒜.rank i) := by
  have d := X.off.mono_left sub
  filter_upwards [𝒮.onto, 𝒞.rank, 𝒞.generates ζ z, 𝒜.n_pos, 𝒯.test, 
    𝒞.share t X.p X.m (apart.mono_left 𝒮.subset) (Set.disjoint_iUnion_right.1 (X.off.mono_left (Set.union_subset (𝒮.subset.trans sub) sub'))) X.disjoint]
    with i ⟨o, _⟩ r ⟨θ₀, p₀, gen⟩ n test le
  have : HasLim (𝒞.kernel i) := .of_on 𝒞.countable (𝒞.on_kernel i)
  have : NeZero (𝒜.n i) := ⟨n.ne'⟩
  have b z := on_productKer (p := X.p) (m := X.m) (𝒯.on_mirrored (R := R) i z)
  have b' z := on_productKer (p := X.p) (m := X.m) fun m => red.on (E.emb.on (((ℋ.Q.turn 𝒜.t).near (𝒜.s i)).on_value z m))
  have a' z := red.on (𝒮.on_gauss (𝒜.k i) z)
  refine ⟨?_, fun J j θ p => (o.shares t apart (𝒮.lies i) (𝒮.on_kernel i) a' (fun z => On.compl (b z) d) (fun z => On.compl (b' z) d) p p₀ (fun H q =>
    share_pow t _ q 𝒞.old (fun _ _ _ _ f X n => by rw [𝒞.point_old]; simp [test H q, n])
      (𝒮.countable.union (Set.countable_iUnion fun a => S.countable.image (X.p a))) (fun z => Class.sup _ (On.inl (𝒮.on_kernel i z)) (On.inr (b z)))
      (fun z => Class.sup _ (On.inl (a' z)) (On.inr (b' z))) (le · · H q)) j).trans ?_⟩
  · simp only [o.rank]
    grw [Weight.const_mul, mul_left_comm, gen]; gcongr; exact reducedExcess_le_excess _ _ p₀
  have : (𝒯.w i fun z => exc ⊤ (𝒞.kernel i z)) = 𝒜.rank i := (Weight.congr _ fun _ => (Samp.rank_sampledSystem ..).symm).trans (r.mean_eq.trans (by simp))
  gcongr; rw [Weight.map_sub]; linarith

theorem _root_.RankTwoForms.Congruence.BoundedBasesWithSubsystem.Carried.hasLim (𝒞 : E.Carried 𝒜 𝒯) {D} (s : Retraction 𝒞.field.incl D) {ι : Type} [Finite ι] {C : S.const.lin.Sub ι}
    (o : On Dᶜ C) : HasLim fun i => 𝒞.point i (s (red (E.emb (nearEmb S (turnEmb 𝒜.t S ℋ.f) (𝒜.s i) C)))) :=
  have ⟨_, u, o'⟩ := exists_on C
  .of_on (u.union s.countable) fun i => (𝒞.point i).on (s.on (red.on (E.emb.on (SitedFieldEmbedding.on _ o))) (red.on (E.emb.on (SitedFieldEmbedding.on _ o'))))

include lim in
theorem _root_.RankTwoForms.Congruence.BoundedBasesWithSubsystem.Carried.lim_const (𝒞 : E.Carried 𝒜 𝒯) {D} (s : Retraction 𝒞.field.incl D) {ι : Type} [Finite ι] {C : S.const.lin.Sub ι}
    (o : On Dᶜ C) : (𝒱.lim fun i => 𝒞.point i (s (red (E.emb (nearEmb S (turnEmb 𝒜.t S ℋ.f) (𝒜.s i) C))))) = (𝒯.emb V).comp B.f C := by
  obtain ⟨X, _, e, t⟩ := 𝒜.const C
  have := 𝒞.hasLim s o
  obtain ⟨⟨U, u, oX⟩, U', u', oC⟩ := And.intro (HasLim.exists_on X) (exists_on C)
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint (u'.mono (Set.inter_subset_left (t := Dᶜ))) u s.countable (by grind)
  replace fix := On.fixed (On.inter oC o) fix
  rw [Valued.lim, lim.point, SitedFieldEmbedding.comp_apply, ← show P.limit.lim (fun i => perm g (X i)) = B.f C by rw [← fix]; simp [← e], 𝒯.emb_lim]
  refine V.lim_eq_of_tendsto (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) t)
  have off := 𝒞.old.on (On.compl (On.image (oX i) g) d)
  grw [← 𝒞.point_old, (𝒞.point i).dist_le, ← s.fixes off, s.dist_le (red.on (E.emb.on (SitedFieldEmbedding.on _ o))) (𝒞.field.incl.on off), 𝒞.incl_old,
    ← E.scales.res_red, ← E.scales.res_red, Emb.dist_eq]
  conv_lhs => rw [← fix]
  simp only [SitedFieldEmbedding.map_perm, Galois.Point.map_perm, Emb.dist_eq, le_rfl]

include lim in
theorem takes {D} (s : Retraction 𝒞.field.incl D) (apart : Disjoint T D) (J : P.I → E.K.Res.Sub Unit) [HasLim J] (off : ∀ i, On Dᶜ (J i)) {A} (o' : On (T ∪ D)ᶜ A)
    (t : ∀ N : Normal S T, E.Takes 𝒜 𝒮.g J N (δ + exc A N.fn)) :
    𝒱.stages.Takes 𝒮.target.reduce (𝒱.lim fun i => (𝒮.s i).β.image (𝒞.point i (s (J i)))) A δ := by
  have o : On Tᶜ A := On.mono o' (by simp)
  obtain ⟨U, u, oJ⟩ := HasLim.exists_on J
  have c := 𝒮.countable.union u
  have : HasLim fun i => (𝒮.s i).β.image (𝒞.point i (s (J i))) := .of_on (c.union s.countable) fun i =>
    Class.relImage _ (On.inl (On.inl (𝒮.lies i).β)) ((𝒞.point i).on (s.on (off i) (On.inr (oJ i))))
  refine .of_near o (𝒱.rep _) fun ε e => ?_
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, 7 * η = ε := ⟨ε / 7, by positivity, by ring⟩
  obtain ⟨N, near⟩ := exists_near (S := S) (𝒮.countable.union s.countable) o' p
  replace t : E.Takes 𝒜 𝒮.g J N (δ + exc A N.fn) := t ⟨N.p, N.m, N.C, fun a => (N.off a).mono_left le_sup_left, On.mono N.on_C (by simp)⟩
  obtain ⟨U', u', oN⟩ := exists_on_eval (K := ℋ.K) N
  have sub : T ⊆ T ∪ U ∪ U' ∪ D := fun _ h => .inl (.inl (.inl h))
  have sub' := Set.union_subset sub Set.subset_union_right
  obtain ⟨X⟩ := nonempty_piece N ((c.union u').union s.countable) sub' p
  have offC : On Dᶜ X.C := On.mono X.on_C (by simp)
  have d := X.off.mono_left sub
  have cX : X.sites.Countable := Set.countable_iUnion fun _ => S.countable.image _
  obtain ⟨b, Z, rb, -, dZ, ob⟩ := 𝒱.stages.value.exists_off (𝒮.countable.union cX) (X := N.fn)
    (by rw [Set.compl_union]; exact On.inter (On.mono (on_eval N _ S.on_member) (by simp)) (X.on_eval _ S.on_member))
  rw [Set.disjoint_union_left] at dZ
  refine ⟨_, b, rb, fun x => On.compl (ob x) dZ.1, by grw [excess_le_dist₂, dist_comm, near]; linarith, ?_⟩
  have := 𝒞.hasLim s offC
  have rπ := lim.values_product X.disjoint X.m
  have rc := 𝒱.stages.value_const (C := X.C) (𝒞.lim_const lim s offC ▸ 𝒱.rep fun i => 𝒞.point i (s (red (E.emb (nearEmb S (turnEmb 𝒜.t S ℋ.f) (𝒜.s i) X.C)))))
  let W := 𝒱.stages.value
  have err := tendsto_mean (((W.dist (W.sup rb rπ) (W.comap X.e (W.sup rc (W.pow X.ι rπ)))).add ((W.exc rc (W.pow X.ι rπ)).sub_const X.share).abs).add
    (((W.rk rπ).const_sub 1).sub_const X.rank).abs) ((bdd_dist.add (bdd_excess₂.sub (.const _)).abs).add (((Bdd.const _).sub bdd_rk).sub (.const _)).abs)
  simp only [rk_productKer X.disjoint S.on_member fun _ => S.rk_member, sub_self, abs_zero, add_zero] at err
  have α0 : 0 < X.rank := by positivity
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt (half_pos (mul_pos p α0)) (Nat.card X.ι + X.share)
  filter_upwards [𝒱.pos, err.eventually_le_const (X.near.trans_lt (lt_add_of_pos_right _ (half_pos (mul_pos p α0)))),
    𝒱.index.eventually ((t η p).and (𝒜.n_pos.and (𝒮.r_le.and (𝒮.ae_rank.and (𝒮.shares s apart X sub Set.subset_union_right ζ0)))))]
    with ⟨θ, i⟩ (q : 0 < θ) err ⟨⟨J₀, lt, gauss⟩, n, two, ae, full, shares⟩
  dsimp only at err lt gauss n two ae full shares ⊢
  obtain ⟨σ, Z', fix, -, -, dZ', oJ'⟩ := exists_perm_fresh ((c.union u').mono (Set.inter_subset_left (t := Dᶜ))) (cX.union s.countable) J₀
  have offJ : On Dᶜ (perm σ J₀) := On.mono oJ' (Set.union_subset Set.inter_subset_right (dZ'.mono_left le_sup_right).subset_compl_left)
  replace oJ' : On X.sitesᶜ (perm σ J₀) := On.compl oJ' ((X.off.symm.mono_right (inf_le_left.trans le_sup_left)).union_right (dZ'.mono_left le_sup_left))
  have r0 := 𝒞.rank_pos i
  let x := red.comp E.emb.toPoint
  let A z := (𝒮.g i).preimage ((red (E.kernel (𝒜.k i) z)).pow _)
  have oA z : On T (A z) := Class.relPreimage _ (𝒮.on_g i) (Class.pow _ (red.on (𝒮.on_gauss _ z)))
  have h₁ := X.gauss sub' x ((𝒞.generic.twist (.act S (nearTurn 𝒜.t))).twist (.act S (.of 1 (𝒜.s i)))) (fun z => On.inl (oA z)) (ρ := 𝒜.n i * 𝒜.rank i) (fun z => by
    rw [show 1 - rk (A z) = exc ⊤ (A z) by simp [exc], excess_preimage_eq_image]
    grw [excess_mono₃ le_top le_rfl, ← pow_top, excess_pow, Nat.card_fin, ← red.map_top, red.excess_spec_le, BoundedBasesWithSubsystem.kernel, excess_preimage_eq_image]
    simp [show (E.basis (𝒜.k i)).image ⊤ = _ from E.range _, (𝒞.valid _).rank_eq]) oJ' (by positivity)
  have h₂ : (ℋ.surface.g fun z => exc (perm σ J₀) (A z ⊔ x (N.eval (nearEmb S (turnEmb 𝒜.t S ℋ.f) (𝒜.s i)) (((ℋ.Q.turn 𝒜.t).near (𝒜.s i)).value z)))) ≤ (δ + η + η) * (𝒜.n i * 𝒜.rank i) := by
    refine ((Weight.congr _ fun z => ?_).trans_le gauss).trans (by grw [excess_le_dist₂, near])
    have v := ((ℋ.Q.turn 𝒜.t).near (𝒜.s i)).on_value z
    rw [← On.fixed (Class.sup _ (On.inter (On.inl (On.inl (oA z))) (On.compl (oA z) apart.symm))
      (x.on (On.inter (On.inr (oN _ v)) (On.mono (on_eval N _ v) (by simp))))) fix, Emb.excess_hom_eq, ← excess_preimage_eq_image, Lin.Sub.pow_sup,
      preimage_sup_pow (𝒮.on_g i) (Class.pow _ (red.on (𝒮.on_gauss _ z))) (red.on (E.emb.on (On.mono (on_eval N _ v) (by simp)))), pow_unit]; rfl
  replace lt : exc (J i) (perm σ J₀) ≤ η := by rwa [← On.fixed (On.inter (On.inl (On.inr (oJ i))) (off i)) fix, Emb.excess_hom_eq]
  generalize perm σ J₀ = J' at *
  refine ⟨redMod θ ((𝒮.s i).β.image (𝒞.point i (s J'))), by simp [target], ?_, ?_⟩
  · grw [(redMod θ).excess_spec_le, Lin.Map.excess_image_le₄, (𝒞.point i).excess_spec_le, s.exc_value_le₂ (off i) offJ, lt]; linarith
  have oπ z := on_productKer (p := X.p) (m := X.m) (𝒯.on_mirrored (R := R) i z)
  replace offC := x.on ((nearEmb S (turnEmb 𝒜.t S ℋ.f) (𝒜.s i)).on offC)
  have oC := s.off apart offC (x.on (SitedFieldEmbedding.on _ (On.mono X.on_C (by simp))))
  have h₃ := (𝒯.w i).mono_ae (ae.mono fun z r => (le_rankModulo_map_sup_add_dist X.e (flat_redMod θ _) (flat_redMod θ _) ((redMod θ).on (𝒮.on_ker i z))
    (On.compl (ob ⟨(θ, i), z⟩) dZ.1) ((redMod θ).on ((𝒞.point i).on oC)) d ((redMod θ).on (oπ z))
    ((redMod θ).on (show On X.sitesᶜ ((𝒮.s i).β.image _) from Class.relImage _ (On.compl (𝒮.lies i).β d.symm) ((𝒞.point i).on (s.off (X.off.symm.mono_right le_sup_right) offJ oJ')))) (On.compl (ob _) dZ.2)
    (by rwa [(redMod θ).rk_eq] : _ ≤ 𝒮.target.r i) X.rank X.share).trans (add_le_add_left
      (show _ ≤ excMod θ (turn (𝒮.s i).β.graph (𝒞.point i (s (J'.map X.e ⊔ x (nearEmb S (turnEmb 𝒜.t S ℋ.f) (𝒜.s i) X.C))))) ((𝒮.ker i z ⊔ productKer X.p X.m (𝒯.mirrored i P.ξ z)).pow X.ι) by
        rw [excMod_eq_excess _ _ q, Lax.map_pow, (redMod_indep q (𝒮.on_ker i z) (On.compl (oπ z) d)).2]
        refine excess_mono₃ ?_ le_rfl
        grw [← turnEmb_apply (𝒮.s i).isPacking, ← (turnEmb (𝒮.s i).isPacking).mono ((𝒞.point i).mono ((sup_le_sup_right (s.map_le X.e offJ) _).trans
          (s.sup_le (Class.map _ offJ) offC))), turnEmb_apply, ← (𝒮.s i).le_turn X.e (s J') (𝒮.lies i) oC, ← (redMod θ).sup_le, ← (redMod θ).map_le]) _))
    ((bdd_excess₂.mul (.const _)).add (((Bdd.const _).sub bdd_rk).mul (.const _)))
    ((bdd_excMod' ..).add ((Bdd.const _).mul ((bdd_dist.add (bdd_excess₂.sub (.const _)).abs).add (((Bdd.const _).sub bdd_rk).sub (.const _)).abs)))
  rw [Weight.map_add, Weight.map_add, Weight.mul_const, Weight.mul_const, Weight.const_mul] at h₃
  have key := (shares _ (Class.sup _ (Class.map _ offJ) offC) θ q).trans (add_le_add_left h₁ _)
  have pos := 𝒮.target.pos i
  replace h₃ := h₃.trans (add_le_add key (mul_le_mul_of_nonneg_left err pos.le))
  simp only [(redMod θ).rk_eq] at h₃
  have : 0 ≤ X.share := exc_nonneg ..
  grw [two, ← full] at h₃
  replace h₂ := mul_le_mul_of_nonneg_right h₂ α0.le
  refine (div_le_div₀ ((𝒯.w i).nonneg fun z => exc_nonneg (redMod θ ((𝒮.s i).β.image (𝒞.point i (s J')))) (redMod θ (𝒮.ker i z) ⊔ b ⟨(θ, i), z⟩))
    ((𝒯.w i).mono' (Bdd.exc ..) (Bdd.exc ..) fun z => ?_) (by positivity) (𝒮.lt_r i).le).trans ((div_le_iff₀ (by positivity)).2 (le_of_mul_le_mul_right ?_ α0))
  · rw [pow_unit]; exact excess_mono₃ le_rfl (sup_le_sup_right (Lax.mono _ (𝒮.ker_le i z)) _)
  linear_combination h₃ + h₂ + (𝒜.n i * 𝒜.rank i) * small.le + (𝒜.n i * 𝒜.rank i) / 2 * (mul_pos p α0).le

end Sources
end BoundedBasesWithSubsystem.Carried
end RankTwoForms.Congruence
