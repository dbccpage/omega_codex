import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedPoleRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SubspaceReduction

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over NearSectionPair FormsAsCovers.Tuples Lin.Sub
open Grand.Limit (Divisors)
open Inner.Folding (fresh)

variable {F Ω P ρ : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} [Fintype ρ]
  [DecidableEq ρ] {deg : ρ → Deg H} {φ : F →ₒ Ω} {U : Set Site} {ζ : ℝ}

theorem Defines.exists_system {R : Set F} (zero : 0 ∈ R) {n} {J : Submodule Fᵐᵒᵖ F} : (Defines R n fun _ y => y ∈ J) →
    ∃ x : Fin (n + 1) → Fin (n + 1) → F, (∀ i j, x i j ∈ R) ∧ solve (fun i j => left (x i j)) 0 = J := by
  rintro ⟨α, _, _, b, E, size, mem, e⟩
  obtain ⟨k⟩ := Fintype.card_eq (α := Fin n) (β := α ⊕ Fin (n - Fintype.card α)) |>.1 (by simp [size])
  obtain ⟨f, z⟩ : ∃ f : Fin (n + 1) ≃ Option _, f 0 = none := ⟨(finSuccEquiv n).trans k.optionCongr, by simp⟩
  let x : Option (α ⊕ Fin (n - Fintype.card α)) → Option (α ⊕ Fin (n - Fintype.card α)) → F := (·.elim 0 (Sum.elim (fun i j => j.elim (b i) (Sum.elim (E i) 0)) 0))
  have m : ∀ i j, x i j ∈ R := by rintro (_ | i | _) (_ | j | _) <;> simp [x, zero, mem]
  refine ⟨fun i j => x (f i) (f j), fun _ _ => m _ _, SetLike.ext fun y => mem_solve.trans (.trans (f.injective.surjective_comp_right.exists.trans ?_) (e 0 y).symm)⟩
  simp only [Function.comp, z, fun i (v : _ → F) => f.sum_comp fun j => left (x i j) (v j), fun v : _ → F => f.forall_congr_right (q := fun i => ∑ j, left (x i j) (v j) = 0)]
  exact ⟨fun ⟨v, h, e⟩ => ⟨(v <| some <| .inl ·), fun i => by simpa [x, e] using h (some (.inl i))⟩,
    fun ⟨v, h⟩ => ⟨(·.elim y (Sum.elim v 0)), by rintro (_ | i | _); exacts [by simp [x], by simpa [x] using h i, by simp [x]], rfl⟩⟩

theorem Standard.Jets.mono {K : Type} [OpField K] [Consts K F] {S : Exchange K F} {W : Standard S φ U} {C D y z} (h : W.Jets C y z) (p : 0 ≤ C) (l : C ≤ D) : W.Jets D y z :=
  ⟨W.mono l h.mem, h.lies, h.poly.mono ⟨l, l⟩, fun {n} k x => by
    rw [← W.act_one (sub_nonneg.2 k) (sub_le_sub_left l n) x, ← h.eq (l.trans k), W.act_act (W.one_mem (by linarith)) (by simpa using h.mem), mul_one]⟩

section
variable {R : Inner Y H A} (G : R.Folding deg)

theorem exists_span (c : U.Countable) {Z : A.L.Sub Unit} (o : On (B.rows ∪ R.site '' U) Z) : ∃ V : A.L.Sub Unit, On (B.rows ∪ R.site '' U) V ∧
    (∀ N, V ≤ N ↔ ∀ s ∈ fresh Y deg U, img (G.fold s) Z ≤ N) ∧ ∀ t, mass (⨆ s : fresh Y deg U, (inside Z).map (left (G.fold (t * s)))) = rk (img (G.fold t) V) := by
  obtain ⟨V, least, rank⟩ := exists_hull fun s : fresh Y deg U => img (G.fold s) Z
  replace least (N) := (least N).trans Subtype.forall
  refine ⟨V, ⟨_, le_rfl, (B.countable.mono Set.subset_union_left).union (c.image _), fun g fix => ?_⟩, least, fun t => by simpa only [mass, ← inside_img, map_mul, img_mul] using rank (G.fold t)⟩
  have inv (t) (m : t ∈ B.rows ∪ R.site '' U) : g⁻¹ t = t := Equiv.Perm.inv_eq_iff_eq.2 (fix t m).symm
  obtain ⟨k, e⟩ := R.exists_perm (inv · <| .inl ·)
  refine (eq_of_le_of_rk_le ((least _).2 fun s m => ?_) (by simp)).symm
  have l := (perm g).mono ((least V).1 le_rfl (blocks.copy k s) ((Lies.image m k).mono (Set.image_subset_iff.2 fun t n m =>
    n (k.injective (R.site.injective ((e _).symm.trans (inv _ (.inr ⟨_, m, rfl⟩)))) ▸ m))))
  rwa [G.fold_copy (inv · <| .inl ·) e, ← img_smul, smul_inv_smul, show perm g Z = Z from o.elim fun _ h => h.2.2 g (fix · <| h.1 ·)] at l

theorem exists_fresh (c : U.Countable) {s} (o : Lies (R.site '' U)ᶜ (G.fold s)) : ∃ t ∈ fresh Y deg U, G.fold t = G.fold s := by
  obtain ⟨V, sub, count, o⟩ := o.exists_countable
  obtain ⟨J, d⟩ := exists_avoid c
  obtain ⟨g, fix, l⟩ := Free.exists_into (count.preimage R.site.injective) (Nominal.lies fun i j => s.1 i j) J
  refine ⟨blocks.copy g s, l.mono (Set.union_subset (fun t m n => sub m.1 ⟨t, n, rfl⟩) d.subset_compl_right),
    (G.fold_copy (fun t m => g.viaEmbedding_apply_of_notMem R.site t (R.range_site.le · m)) (g.viaEmbedding_apply R.site) s).trans (o.fixed fun t m => ?_)⟩
  obtain ⟨t, rfl⟩ | n := em (t ∈ Set.range R.site)
  exacts [(g.viaEmbedding_apply ..).trans (congrArg _ (fix t m)), g.viaEmbedding_apply_of_notMem _ _ n]

end

variable (Y deg) in
class IsChain : Prop where
  out (i j) (s : ℕ × ℕ × ℕ → Y.Ring) : (∀ q, s q ∈ Y.all.sec ↑(deg i - deg j)) → Y.seq s ∈ Y.wideSec ↑(deg i - deg j)

namespace Sites
variable [Consts Y.C F] [Serves Y.C F] {o : Deg H} {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {N : Sites T A} (W : Standard S φ T.reserved)
  {k : Deg H → ℕ} {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (k a)} (G : (inner R).Folding deg)

variable (T) in
def _root_.FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.spread (s : Prime.blocks Y deg) : Matrix ρ ρ Y.flat.Fn := s.1.map fun s => Y.seq (QuaternionForms.move T.free s)

variable [chain : IsChain Y deg]

omit [Serves Y.C F] in
theorem spread_mem (s : Prime.blocks Y deg) (i j) : Y.seq (QuaternionForms.move T.free (s.1 i j)) ∈ Y.wideSec ↑(deg i + o - (deg j + o)) := by
  have m := (T.isFree_block o s i j).mem
  rw [add_sub_add_right_eq_sub] at m ⊢; exact chain.out i j _ m

omit [Serves Y.C F] in
theorem spread_near (s : Prime.blocks Y deg) : T.spread s ∈ T.near (deg · + o) 0 := fun i j => by rw [map_zero, add_zero]; exact spread_mem s i j

variable {W} in
def Entry.pair {D} (e : N.Entry deg W D) : Op A.L × Matrix ρ ρ Y.flat.Fn := (e.val G, .of fun i j => T.spread e.s i j * up T.ι e.z)

variable {W} in
def Entry.polar {D} (e : N.Entry deg W D) : Polar W G D := ⟨e, _, _, G.isPolar_fold (T.isConvex zero_le_one) (T.nonneg zero_le_one) e.s, near_mono zero_le_one (spread_near e.s)⟩

def pairs : Subring (Op A.L × Matrix ρ ρ Y.flat.Fn) := .closure (⋃ D, .range (Polar.pair (W := W) (D := D) (G := G)))

def level (D : ℕ) : AddSubgroup (Op A.L) := ((pairs W G).toAddSubgroup ⊓ (T.near (deg · + o) (whole (D, D))).comap (.snd ..)).map (.fst ..)

theorem pair_entry (D s) : (N.entry W D s).pair G = (G.fold s, T.spread s) := Prod.ext (mul_one _) (Matrix.ext fun _ _ => (congrArg _ (map_one (up T.ι))).trans (mul_one _))

theorem fold_mem (s) : (G.fold s, T.spread s) ∈ pairs W G := Subring.subset_closure (Set.mem_iUnion.2 ⟨0, (N.entry W 0 s).polar G, pair_entry W G 0 s⟩)

theorem fold_level (D s) : G.fold s ∈ level W G D := ⟨_, ⟨fold_mem W G s, near_mono (whole_nonneg _) (spread_near s)⟩, rfl⟩

theorem level_mono : Monotone (level W G) := fun _ _ l => AddSubgroup.map_mono (inf_le_inf_left _ (AddSubgroup.comap_mono (near_mono (whole_mono (Prod.mk_le_mk.2 ⟨l, l⟩)))))

variable {W G} {Z V : A.L.Sub Unit} {c D : ℕ}

theorem level_mul {x y} : x ∈ level W G D → y ∈ level W G D → x * y ∈ level W G (2 * D) := by
  rintro ⟨x, p, rfl⟩ ⟨y, q, rfl⟩; exact ⟨x * y, ⟨(pairs W G).mul_mem p.1 q.1, near_mono (by simp [whole_apply, two_mul]) (near_mul p.2 q.2)⟩, rfl⟩

variable (G) in
theorem Entry.near (e : N.Entry deg W D) : (e.pair G).2 ∈ T.near (deg · + o) (whole (D, D)) := fun i j =>
  Y.wide.mul (spread_mem e.s i j) (T.poly_mem (whole_nonneg (D, D)) e.jets.poly)

variable (G) in
theorem Entry.mem (e : N.Entry deg W D) : e.val G ∈ level W G D := ⟨_, ⟨Subring.subset_closure (Set.mem_iUnion.2 ⟨D, e.polar G, rfl⟩), e.near G⟩, rfl⟩

omit chain in
theorem Polar.low (p : Polar W G D) : p.pair.2 ∈ T.near (deg · + o) (whole (D + 1, D + 1)) := fun i j => by
  rw [show whole (D + 1, D + 1) = 1 + whole (D, D) by ext <;> simp [whole_apply, add_comm], map_add, ← add_assoc]
  exact Y.wide.mul (p.near i j) (T.poly_mem (whole_nonneg (D, D)) p.e.jets.poly)

omit chain in
theorem polar_level {x s} (h : G.IsPolar (T.deg 1) x s) (near : s.map (Y.seq <| QuaternionForms.move T.free ·) ∈ T.near (deg · + o) 1) : x ∈ level W G 1 :=
  let p : Polar W G 0 := ⟨N.entry W 0 0, x, s, h, near⟩; ⟨_, ⟨Subring.subset_closure (Set.mem_iUnion.2 ⟨0, p, rfl⟩), p.low⟩, mul_one x⟩

theorem Entry.polar_pair (e : N.Entry deg W D) : (e.polar G).pair = e.pair G := by unfold Polar.pair Entry.pair Entry.polar; rfl

omit chain in
theorem Polar.exists_mono (e : Polar W G D) (l : D ≤ c) : ∃ p : Polar W G c, p.pair = e.pair :=
  ⟨⟨{ e.e with jets := e.e.jets.mono D.cast_nonneg (Nat.cast_le.2 l) }, e.x, e.s, e.eq, e.near⟩, by unfold Polar.pair; rfl⟩

variable (W G) in
theorem exists_sign (D) (s : SignType) : ∃ e : Polar W G D, e.pair = s := by
  obtain ⟨f, e⟩ : ∃ f : Prime.blocks Y deg →+* Op A.L × Matrix ρ ρ Y.flat.Fn, ∀ t, f t = (G.fold t, T.spread t) :=
    ⟨G.fold.prod ((((moveHom T.free).comp Y.seq).mapMatrix).comp (Prime.blocks Y deg).subtype), fun t => by
      rw [RingHom.prod_apply]; exact congrArg _ (Matrix.ext fun i j => (map_move T.free Y.seq seq_smul (t.1 i j)).symm)⟩
  rw [← SignType.map_cast f s]; generalize (s : Prime.blocks Y deg) = t
  exact ⟨(N.entry W D t).polar G, by rw [Entry.polar_pair, pair_entry, e]⟩

variable [inj : Fact (Injects R)]

omit chain in
theorem hasRank_polar (clears : T.Clears) (spans : T.Spans L (deg · + o)) (size : Grows (T.total L (deg · + o)) 1) {α β : Type} [Fintype α] [Fintype β] (x : Matrix α β _)
    (h : ∀ i j, ∃ e : Polar W G D, e.pair = x i j) : T.HasRank L (deg · + o) (D + 1, D + 1) (x.map Prod.snd) (Mx.rk (x.map Prod.fst)) := by
  choose Z e using h
  have t := tendsto_polar clears inj.1 Z
  have low (i j) := (Z i j).low
  simp only [e] at t low
  exact spans.hasRank size low t

variable (W G) in
theorem reflects (clears : T.Clears) (spans : T.Spans L (deg · + o)) : T.Reflects L (deg · + o) (pairs W G : Set (Op A.L × Matrix ρ ρ Y.flat.Fn)) := by
  have zero {M : Type} [AddCommGroup M] [Module Y.flat.Cᵐᵒᵖ M] : mass (⊥ : Submodule Y.flat.Cᵐᵒᵖ M) = 0 := by simp [mass]
  have size := spans.grows (N := fun _ => ⊥) (r := 1) (fun _ _ _ _ => (Submodule.map_bot _).le) (by simpa only [zero, sub_zero] using! tendsto_size G)
  simp only [zero, sub_zero] at size
  have rank {α β : Type} [Fintype α] [Fintype β] {D} := hasRank_polar (W := W) (G := G) (D := D) (α := α) (β := β) clears spans size
  have sign := exists_sign W G
  refine Reflects.closure (R := ⋃ D, .range (Polar.pair (W := W) (D := D) (G := G))) ⟨size, fun α _ _ u => ?_, fun x m => ?_⟩ fun s => Set.mem_iUnion_of_mem 0 (Set.mem_range.2 (sign 0 s))
  · have k := (rank (D := (u + u.swap).1) (1 : Matrix α α _) fun i j => by rw [Matrix.one_apply]; split; exacts [sign _ 1, sign _ 0]).2
    rw [Matrix.map_one _ rfl rfl, Matrix.map_one _ rfl rfl, Mx.rk_one, show ((u + u.swap).1 + 1, (u + u.swap).1 + 1) = u + (u.swap + 1) by ext <;> simp <;> omega] at k
    refine ⟨near_one, k.squeeze (grows_pi size 0) fun v => ?_⟩
    have e := onAll_mul (T := T) (L := L) (a := (deg · + o)) (u := u) (w := u.swap + 1) (x := (1 : Matrix α α _)) (y := 1) near_one near_one v
    rw [Matrix.one_mul] at e; rw [e, map_zero, add_zero, ← total_pi]
    exact ⟨(len_comp ..).2.1, by rw [len, ← Submodule.map_top]; exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (mass_map ..).le⟩
  obtain ⟨D, h⟩ := Eventually.exists (f := (atTop : Filter ℕ)) <| eventually_all.2 fun i => eventually_all.2 fun j => show ∀ᶠ D in atTop, ∃ e : Polar W G D, e.pair = x i j from
    let ⟨C, e, k⟩ := Set.mem_iUnion.1 (m i j); (eventually_ge_atTop C).mono fun _ l => (e.exists_mono l).imp fun _ h => h.trans k
  exact ⟨_, rank x h⟩

theorem exists_span (clears : T.Clears) (spans : T.Spans L (deg · + o)) (count : U.Countable) (sub : ∀ s ∈ fresh Y deg U, Keeps (G.fold s) V)
    (h : FormsAsCovers.Labels.Built (level W G D) c Z) (l : dist V Z ≤ ζ) {u} (above : (D, D) ≤ u) :
    ∃ (E : Fin (4 * size 1 c + 12 + 1) → Fin (4 * size 1 c + 12 + 1) → Op A.L × Matrix ρ ρ Y.flat.Fn) (Z : _),
      (∀ i j, E i j ∈ pairs W G ∧ (E i j).2 ∈ T.near (deg · + o) (whole (D, D))) ∧ solve (fun i j => left (E i j).1) 0 = inside Z ∧ dist V Z ≤ 2 * ζ ∧
      ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, U.Countable →
        ∃ V', Z ≤ V' ∧ dist V V' ≤ 4 * ζ ∧ On (B.rows ∪ N.site '' U) V' ∧ (∀ s, Lies (N.site '' U)ᶜ (G.fold s) → Keeps (G.fold s) V') ∧ ∀ t : Prime.blocks Y deg,
          Grows (fun v => mass (⨆ s : fresh Y deg U, (solve (fun i j => T.on L (deg · + o) v (v + whole u) (E i j).2) 0).map (T.on L (deg · + o) v v (T.spread (t * s.1)))))
            (rk (img (G.fold t) V')) := by
  have sign (s : SignType) : ↑s ∈ (level W G D : Set (Op A.L)) := SignType.map_cast G.fold s ▸ fold_level W G D s
  replace h := defines_built sign (fun _ => .of_mem sign) h
  obtain ⟨s, mem, trim⟩ := G.exists_trim count Z
  obtain ⟨x, m, e⟩ := Defines.exists_system (sign 0) (J := inside (Z ⊓ pre (G.fold s) Z)) <|
    Defines.mono (n := 4 * size 1 c + 12) (by omega) <| (Defines.and sign (Defines.mono (by omega) h) (Defines.comp sign h ((Defines.of_mem sign (fold_level W G D s)).flip.mono (le_size _ c)))).congr
      fun _ y => show _ ↔ y.range ≤ _ by simp [le_pre]
  choose E near val using m
  simp only [← val, AddMonoidHom.coe_fst] at e
  have low : dist V (Z ⊓ pre (G.fold s) Z) ≤ 2 * ζ := by
    nth_rw 1 [← inf_eq_left.2 (img_le_iff.1 (sub s mem))]; grw [dist_inf_inf, dist_pre]; simp; linarith
  have high : dist V (Z ⊔ img (G.fold s) Z) ≤ 2 * ζ := by
    nth_rw 1 [← sup_eq_left.2 (sub s mem)]; grw [dist_sup_sup, dist_img]; simp; linarith
  obtain ⟨p, -, range⟩ := exists_idem (Z ⊓ pre (G.fold s) Z)
  obtain ⟨U₀, few', on⟩ := Inner.Folding.exists_sites (inner R) p
  refine ⟨E, _, near, e, low, _, count.union few', fun U le count => ?_⟩
  obtain ⟨V', on, least, rank⟩ := Yoneda.exists_span G count (Z := Z ⊓ pre (G.fold s) Z) (by
    obtain ⟨V, l, c, h⟩ := on.mono (Set.union_subset_union_right _ (Set.image_mono (Set.subset_union_right.trans le)))
    exact ⟨V, l, c, fun g f => by rw [← range, ← img_top, ← img_smul, h g f]; simp⟩)
  have first : Z ⊓ pre (G.fold s) Z ≤ V' := by simpa only [G.fold.map_one, Tuples.img_one] using (least _).1 le_rfl 1 (one_mem _)
  have b := (least _).2 fun t m => trim t (Lies.mono m (Set.compl_subset_compl.2 (Set.subset_union_left.trans le)))
  refine ⟨V', first, by linarith [dist_between V first b], on, fun t o => ?_, fun t => by
    rw [← rank, ← e]
    exact (reflects W G clears spans).grows_span (Z := E) (u := u) (t := fun s : fresh Y deg U => (G.fold (t * s.1), T.spread (t * s.1))) (pairs W G).zero_mem
      (fun i j => ⟨(near i j).1, near_mono (whole_mono above) (near i j).2⟩) 0 spans
      fun s => ⟨fold_mem W G (t * s.1), spread_near _⟩⟩
  obtain ⟨t, m, e⟩ := exists_fresh G count o
  exact e ▸ img_le_iff.2 ((least _).2 fun s k => img_le_iff.1 (by simpa only [map_mul, img_mul] using (least _).1 le_rfl _ (mul_mem m k)))

end FormsAsCovers.Summit.Prime.Yoneda.Sites
