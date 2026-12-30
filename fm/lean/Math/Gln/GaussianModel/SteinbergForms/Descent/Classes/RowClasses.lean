import Gln.GaussianModel.SteinbergForms.Descent.Classes.Defs
import Gln.GaussianModel.SteinbergForms.Descent.Classes.WildGenericLimit
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Limit
import Gln.GaussianModel.SteinbergForms.Descent.Classes.GenericPoints
import Gln.GaussianModel.SteinbergForms.Descent.Classes.SaturatedConstants

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology MeasureTheory Cyc Legs
open SteinbergRankThree.Constants (Enlargement exists_enlargement)
open Nullstellensatz (FlatExt Family ElementIndices fEmb_congr)

set_option linter.unusedSectionVars false

namespace Cyc
variable {Ω C K K' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P α β : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
  [Tensor C] [Complete C] [Tensor K] [Complete K] [IsRich K] [Tensor K'] [Complete K'] [IsRich K'] {j : PartialFieldEmb F.const K} {j' : PartialFieldEmb F.const K'} {e : G → ℝ} {r : ℕ}

theorem pair_eq_of_common {k : PartialFieldEmb F.const C} {σ σ'} (a : Agrees k σ j) (a' : Agrees k σ' j') {y z : Cyc C F} {v} (b : (y.map σ).IsBundle j v)
    (c : (z.map σ).IsBundle j v) (b' : (y.map σ').IsBundle j' v) (c' : (z.map σ').IsBundle j' v) : pair j' e (y.map σ') (z.map σ') = pair j e (y.map σ) (z.map σ) := by
  obtain ⟨U, u, p⟩ := b.exists_valid; obtain ⟨s, V, k, d, q⟩ := c.exists_apart u
  obtain ⟨t⟩ := exists_test F (width G v) (u.union k)
  have m {K : Lin} [Tensor K] (σ : SitedFieldEmbedding C K) : (z.map σ).move s = (z.move s).map σ := by simp [Cyc.move, Cyc.map]
  replace c := c.move s; replace c' := c'.move s
  rw [← pair_move s, ← pair_move (j := j) s]; simp only [m] at q c c' ⊢
  have p₀ : y.Valid U := p.at' (σ.on_iff.1 p.on); have q₀ : (z.move s).Valid V := q.at' (σ.on_iff.1 q.on)
  rw [b.pair_eq_test c p q d t, b'.pair_eq_test c' (p₀.map _) (q₀.map _) d t]; unfold Test.euler; congr! 5 with g i
  have r := b.root (t.wide i) Set.subset_union_left; have r' := c.root (t.wide i) Set.subset_union_right
  exact (p₀.number_map q₀ (a'.local _) r r' le_rfl).trans (p₀.number_map q₀ (a.local _) r r' le_rfl).symm

theorem RankLe.succ (h : RankLe j e r) : RankLe j e (r + 1) := fun y z v b c =>
  (Matrix.det_succ_row_zero _).trans (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ (h (y ∘ Fin.succ) (z ∘ a.succAbove) v (fun _ => b _) fun _ => c _))

theorem RankLe.det_mul [Fintype α] [Fintype β] (h : RankLe j e r) {y : α → Cyc K F} {z : β → Cyc K F} (b : Bundles j y) (c : Bundles j z)
    (p : Matrix (Fin (r + 1)) α ℝ) (q) : (p * gram j e y z * (q : Matrix β (Fin (r + 1)) ℝ)).det = 0 := by
  have : (gram j e y z).rank ≤ r := by
    clear p q
    induction r with
    | zero => rw [h.kunneth (y := Fin.elim0) (z := Fin.elim0) nofun nofun (by simp) b c]; exact (Matrix.rank_mul_le_right ..).trans ((Matrix.rank_le_card_height _).trans (by simp))
    | succ r ih =>
    by_contra no
    refine no ((ih (rankLe_iff.2 fun _ _ b' c' => ?_)).trans r.le_succ)
    by_contra n; rw [h.kunneth b' c' n b c] at no; exact no ((Matrix.rank_mul_le_right ..).trans ((Matrix.rank_le_card_height _).trans (by simp)))
  by_contra n
  simpa [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit n))] using ((Matrix.rank_mul_le_left _ q).trans (Matrix.rank_mul_le_right p _)).trans this

end Cyc

namespace Descent
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E k k' K K' : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {𝓜 : Model 𝔰} [𝓜.S.Smooth] {e : 𝔾c → ℝ} [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] [Tensor K] [Complete K]
  [Tensor K'] [Complete K'] {α β : Type} {r : ℕ}

theorem legs_ext {σ τ : SitedFieldEmbedding (LegField C.N) K} (h : ∀ (ι : Type) [Finite ι] (A : O.L.Sub ι), C.N.field A →
    σ ((legs C.N).fst A) = τ ((legs C.N).fst A) ∧ σ ((legs C.N).snd A) = τ ((legs C.N).snd A)) : σ = τ :=
  SitedFieldEmbedding.ext fun _ _ _ => (legs C.N).ext (σ.toPartialFieldEmb ⊤) (τ.toPartialFieldEmb ⊤) le_top le_top h (by simp)

theorem agrees_legs {l : Legs C.N K} {l' : Legs C.N K'} (σ : SitedFieldEmbedding K K')
    (h : ∀ (ι : Type) [Finite ι] (A : O.L.Sub ι), C.N.field A → σ (l.fst A) = l'.fst A ∧ σ (l.snd A) = l'.snd A) : Agrees (atLegs 𝓜 l) σ (atLegs 𝓜 l') :=
  fun _ _ _ _ => fEmb_congr (legs_ext (σ := σ.comp l.emb) (τ := l'.emb) fun _ _ A a => by simpa [a] using h _ A a) _

variable (C) in
structure Enlarged (base : PartialFieldEmb (constants O.L) k) where
  K : Lin
  [tensor : Tensor K]
  [complete : Complete K]
  [rich : IsRich K]
  out : Enlargement C.N k K
  base_eq : out.base = base

attribute [instance] Enlarged.tensor Enlarged.complete Enlarged.rich

variable (C) in
@[irreducible] def enlarge (base : PartialFieldEmb (constants O.L) k) : Enlarged C base :=
  Classical.choice (let ⟨K, _, _, 𝓔, b⟩ := exists_enlargement C.N base; have := 𝓔.isRich_holds; ⟨⟨K, 𝓔, b⟩⟩)

variable (C) in
abbrev tower {base : PartialFieldEmb (constants O.L) k} (a : AbsoluteOver base) : Tower C.N :=
  ⟨k, _, _, (enlarge C base).out, (enlarge C ((enlarge C base).out.const.compPartialFieldEmb (enlarge C base).out.base)).out,
    fun _ _ _ n => by rw [Enlarged.base_eq]; exact Enlargement.eq_const_base _ n, by rwa [Enlarged.base_eq]⟩

theorem tower_base {base : PartialFieldEmb (constants O.L) k} (a : AbsoluteOver base) : (tower C a).first.base = base := (enlarge C base).base_eq

theorem exists_tower_hom (T T' : Tower C.N) (i : SitedFieldEmbedding T.K₁ T'.K₁) (h : ∀ (ι : Type) [Finite ι] (X : O.L.Sub ι), Neutral X → i (T.first.old X) = T'.first.old X) :
    ∃ σ : SitedFieldEmbedding T.K T'.K, σ.comp T.second.const = T'.second.const.comp i ∧ ∀ (ι : Type) [Finite ι] (A : O.L.Sub ι), C.N.field A → σ (T.second.old A) = T'.second.old A :=
  (genericOver_of_conjugate (j := T'.second.const.comp i) fun z =>
    ⟨T'.second.act z, SitedFieldEmbedding.ext fun _ _ _ => T'.second.act_const .., fun _ _ _ => T'.second.act_original z⟩).exists_emb T.second
    fun _ _ X n => by rw [SitedFieldEmbedding.comp_apply, ← T.point n, h _ _ n, T'.point n, T'.second.eq_const_base n]

variable (h : ∀ T : Tower C.N, FlatRankLe (atLegs 𝓜 T.legs) e r) (n : Integrable e)
include h n

theorem first_leg {base : PartialFieldEmb (constants O.L) k} (a : AbsoluteOver base) {ξ : ℕ → PartialFieldEmb C.N.field k} (s : Successive C.N ξ)
    (o : ∀ n ⦃ι : Type⦄ [Finite ι] ⦃X : O.L.Sub ι⦄, Neutral X → ξ n X = base X) {𝒰 : Ultrafilter ℕ} (le : (𝒰 : Filter ℕ) ≤ atTop) [IsRich K]
    {𝓔 : Enlargement C.N (FieldUltrapower 𝒰 k) K} (p : 𝓔.Over (PartialFieldEmb.ulim 𝒰 ξ)) : FlatRankLe (atLegs 𝓜 (ofOver p)) e r := by
  have b := tower_base (C := C) a
  replace h := h (tower C a)
  have hom := exists_tower_hom (tower C a) (tower C a)
  let T := tower C a
  obtain ⟨K₁, _, _, 𝓕, f⟩ := exists_enlargement C.N (T.first.const.compPartialFieldEmb base)
  have := 𝓕.isRich_holds
  have point (n) : 𝓕.Over (T.first.const.compPartialFieldEmb (ξ n)) := fun _ _ _ x => by rw [f]; exact congrArg _ (o n x)
  have snd : 𝓕.Over T.first.old := fun _ _ _ x => by rw [f, T.first.eq_const_base x, b]; rfl
  obtain ⟨u, uc, uo⟩ := (genericOver_of_conjugate (j := T.second.const.comp T.first.const) fun z => ⟨T.second.act z, SitedFieldEmbedding.ext fun _ _ _ => T.second.act_const ..,
    fun _ _ _ => T.second.act_original z⟩).exists_emb T.first fun _ _ _ x => by rw [T.second.eq_const_base x, ← T.point x, T.first.eq_const_base x]; rfl
  obtain ⟨w, wc, wo⟩ := (genericOver_of_conjugate (j := u) (ξ := T.legs.fst) fun z => by
    obtain ⟨σ, c, o⟩ := hom (T.first.act z) fun _ _ _ x => by rw [T.first.eq_const_base x, T.first.act_const]
    refine ⟨σ, enlargement_ext T.first (SitedFieldEmbedding.ext fun _ _ X => ?_) fun _ _ A a => by simp only [SitedFieldEmbedding.comp_apply, uo _ _ a]; exact o _ _ a,
      fun _ _ A a => (fEmb_congr c _).trans (congrArg _ (T.first.act_original z a))⟩
    exact (congrArg (σ ·) (fEmb_congr uc X)).trans (((fEmb_congr c _).trans (congrArg (T.second.const ·) (T.first.act_const z X))).trans (fEmb_congr uc X).symm)).exists_emb 𝓕
      fun _ _ _ x => by rw [← snd x, uo _ _ (C.N.act.constants_le x), T.second.eq_const_base x, ← T.point x]; rfl
  let l : Legs C.N K₁ := ⟨𝓕.old, 𝓕.const.compPartialFieldEmb T.first.old, fun {_ _ X Y} x y => by
    rw [← w.rk_eq, Hom.map_inf, wo _ _ x]; erw [(fEmb_congr wc _).trans (uo _ _ y)]; exact T.legs.tendsto x y⟩
  replace h := h.comap (agrees_legs (l := l) w fun _ _ A a => ⟨wo _ _ a, (fEmb_congr wc _).trans (uo _ _ a)⟩)
  obtain ⟨i, ic, io⟩ := Successive.exists_values (fun n => (genericAt_comp T.first.const).2 (s n)) point le
  obtain ⟨x, xc, xo⟩ := (genericOver_of_conjugate (j := T.first.const.upow 𝒰) (ξ := (udiag 𝒰 _).compPartialFieldEmb T.first.old) fun z => ⟨(T.first.act z).upow 𝒰,
    SitedFieldEmbedding.ext_ultralimit fun _ _ _ _ => by simp [T.first.act_const], fun _ _ _ a => by simp [T.first.act_original z a]⟩).exists_emb 𝓔
      fun _ _ _ x => by rw [SitedFieldEmbedding.compPartialFieldEmb_apply, T.first.eq_const_base x, b]; simp [← p x, o _ x]; exact (SitedFieldEmbedding.uprod_udiag (fun _ => T.first.const) _).symm
  exact (h.values 𝓜.tame n O.separating (fun n => (genericAt_comp T.first.const).2 (s n)) point le ic io).comap (σ := x) fun _ _ _ _ => fEmb_congr (legs_ext (σ := x.comp (ofOver p).emb) (τ := i.comp l.emb)
    fun _ _ A a => by
      simp only [SitedFieldEmbedding.comp_apply, Legs.emb_fst _ a, Legs.emb_snd _ a]
      exact ⟨(fEmb_congr xc _).trans ((SitedFieldEmbedding.uprod_ultralimit ..).trans (io _ _ a).symm), (xo _ _ a).trans (fEmb_congr ic _).symm⟩) _

theorem second_leg {base : PartialFieldEmb (constants O.L) k} (a : AbsoluteOver base) {ξ : ℕ → PartialFieldEmb C.N.field k} (s : Successive C.N ξ)
    (o : ∀ n ⦃ι : Type⦄ [Finite ι] ⦃X : O.L.Sub ι⦄, Neutral X → ξ n X = base X) {𝒰 : Ultrafilter ℕ} (le : (𝒰 : Filter ℕ) ≤ atTop) {l : ℕ → Legs C.N (FieldUltrapower 𝒰 k)}
    (fst : ∀ n (ι : Type) [Finite ι] (A : O.L.Sub ι), C.N.field A → (l n).fst A = ulim 𝒰 (ξ · A)) (t : Successive C.N fun n => (l n).snd) :
    RankLe (.ulim 𝒰 fun n => atLegs 𝓜 (l n)) e r := by
  obtain ⟨K, _, _, 𝓔, b⟩ := exists_enlargement C.N ((udiag 𝒰 k).compPartialFieldEmb base)
  have := 𝓔.isRich_holds
  have p : 𝓔.Over (PartialFieldEmb.ulim 𝒰 ξ) := fun _ _ _ x => by simp [b, o _ x]
  have q (n) : 𝓔.Over (l n).snd := fun _ _ _ x => ((l n).snd_neutral x).trans ((fst n _ _ (C.N.act.constants_le x)).trans (p x))
  obtain ⟨i, c, old⟩ := t.exists_values q le
  exact ((first_leg h n a s o le p).values 𝓜.tame n O.separating t q le c old).rankLe.comap (σ := .id _) fun _ _ _ _ =>
    fEmb_congr (legs_ext (σ := .ulim 𝒰 fun n => (l n).emb) (τ := i.comp (ofOver p).emb) fun _ _ A a => by
      simp only [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.ultralimit_apply, Legs.emb_fst _ a, Legs.emb_snd _ a, fst _ _ _ a]
      exact ⟨(fEmb_congr c _).symm, (old _ _ a).symm⟩) _

variable (C) in
abbrev RowIndex (n : ℕ) : Type := ℕ × ElementIndices (LegField C.N) n ⊕ ℕ

omit h n in
theorem exists_copies {A : AbsoluteExt k} (sat : A.Saturated (ℕ × RowIndex C ·)) {base : PartialFieldEmb (constants O.L) k} (R : Row k' C.N (A.j.compPartialFieldEmb base)) {J : Type} [Countable J]
    (p : J → Mark k') : ∃ (D : Lin) (_ : Tensor D) (_ : Complete D) (u : SitedFieldEmbedding D k') (l : ℕ → Legs C.N D) (B : AbsoluteExt k) (σ : ℕ → SitedFieldEmbedding D B.Ω),
      (∀ a, u.range (p a).sub) ∧ (∀ n (ι : Type) [Finite ι] (X : O.L.Sub ι), C.N.field X → u ((l n).fst X) = (R.legs n).fst X ∧ u ((l n).snd X) = (R.legs n).snd X) ∧
      Successive C.N (fun n => (σ n).compPartialFieldEmb (l 0).fst) ∧ ∀ n ⦃ι : Type⦄ [Finite ι] ⦃X : O.L.Sub ι⦄, Neutral X → σ n ((l 0).fst X) = B.j (base X) := by
  choose f hf using fun n => Set.countable_iff_exists_subset_range.1
    ((Set.countable_range fun a => (⟨_, (p a).sub⟩ : Σ n, ElementIndices k' n)).preimage (sigma_mk_injective (i := n)))
  let B : Nullstellensatz.Family (RowIndex C) k' := fun n => Sum.elim (fun a => (R.legs a.1).emb a.2) (f n)
  obtain ⟨D, _, _, u, e⟩ : ∃ (D : Lin) (_ : Tensor D) (_ : Complete D) (u : SitedFieldEmbedding D k'), u.range = (R.emb.comp A.j).range ⊔ B.field :=
    ⟨_, _, inferInstance, SubField.incl _, SubField.range_incl _⟩
  have mem (n a) : u.range (B n a) := e.ge (SubField.sup_right (B.mem_field n a))
  obtain ⟨c, hc⟩ := u.exists_lift (R.emb.comp A.j) fun _ _ X => e.ge (SubField.sup_left (SitedFieldEmbedding.range_self _ X))
  choose x hx using fun n => u.exists_lift (R.legs n).emb fun _ _ X => (Nullstellensatz.mem_toFin _).1 (by
    simpa only [B, Sum.elim_inl, Nullstellensatz.toFin, Lax.map_reindex] using mem _ (.inl (n, Nullstellensatz.toFin X)))
  choose B' _ hB using id mem
  have legs (n) (ι : Type) [Finite ι] (X : O.L.Sub ι) (a : C.N.field X) :
      u (((legs C.N).map (x n)).fst X) = (R.legs n).fst X ∧ u (((legs C.N).map (x n)).snd X) = (R.legs n).snd X :=
    ⟨(hx n _).trans (Legs.emb_fst _ a), (hx n _).trans (Legs.emb_snd _ a)⟩
  obtain ⟨A', σ, k, s⟩ := sat.exists_successive R.absolute (c := c) (B := B') (u := u) (ξ := ((SteinbergForms.legs C.N).map (x 0)).fst) (by
      have : u.range ≤ (c.range ⊔ Family.field B').image u := e.trans_le (sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨c X, SubField.sup_left (c.range_self X), hc X⟩)
        (Family.field_le.2 fun n a => ⟨_, SubField.sup_right (Family.mem_field (B := B') n a), hB n a⟩))
      exact top_unique fun _ _ X _ => by obtain ⟨Y, y, e⟩ := this (u.range_self X); exact u.eq_iff.1 e ▸ y)
    (SitedFieldEmbedding.ext fun _ _ => hc) fun _ _ X _ z a m => by simpa only [SitedFieldEmbedding.compPartialFieldEmb_apply, legs _ _ _ a, legs _ _ _ (C.N.act.mem z a)] using R.generic z a m
  refine ⟨D, _, ‹_›, u, _, A', σ, fun a => ?_, legs, s, fun n _ _ X m => .trans (congrArg (σ n ·) (u.eq_iff.1 ?_)) (fEmb_congr (k n) _)⟩
  · obtain ⟨i, e⟩ := hf _ (a := (p a).sub) ⟨a, rfl⟩; exact e ▸ mem _ (.inr i)
  exact (legs 0 _ _ (C.N.act.constants_le m)).1.trans ((R.fst_base m).trans (hc _).symm)

set_option maxHeartbeats 800000 in
theorem OnRow.det_eq_zero {A : AbsoluteExt k} (sat : A.Saturated (ℕ × RowIndex C ·)) {base : PartialFieldEmb (constants O.L) k} (abs : AbsoluteOver base) {M : α → β → ℝ}
    (row : OnRow 𝓜 e (A.j.compPartialFieldEmb base) M) (p : Fin (r + 1) → α) (q) : ((Matrix.of M).submatrix p q).det = 0 := by
  classical
  obtain ⟨k', _, _, _, R, ι, _, y, y', c, c', b, b', eq⟩ := row
  let z : (Fin (r + 1) × ι) ⊕ (Fin (r + 1) × ι) → _ := Sum.elim (fun a => y (p a.1) a.2) fun a => y' (q a.1) a.2
  choose T ψ v fr cell b using show ∀ a, Steady 𝓜 R.legs (z a) from Sum.forall.2 ⟨fun _ => b .., fun _ => b' ..⟩
  obtain ⟨w, big⟩ := Finite.exists_le v
  replace b (a n) := (b a n).mono (big a)
  choose m keeps using fun a n => exists_marks (b a n).eventually
  obtain ⟨D, _, _, u, l, B, σ, mem, legs, s, o⟩ := exists_copies sat R fun x : _ × ℕ × Option ℕ =>
    x.2.2.elim ⟨Nullstellensatz.toFin (z x.1 x.2.1).rel, Set.countable_empty, On.mono (exists_on _).choose_spec.2 (by simp)⟩ (m x.1 x.2.1)
  choose X _ hX using fun a n => (Nullstellensatz.mem_toFin _).1 (mem (a, n, none))
  let 𝒰 := hyperfilter ℕ; let τ := SitedFieldEmbedding.ulim 𝒰 σ
  have rank := second_leg h n (base := B.j.compPartialFieldEmb base) (abs.trans B.absolute) s o Nat.hyperfilter_le_atTop (l := fun n => (l n).map τ)
    (fun n _ _ A a => congrArg (τ ·) (u.eq_iff.1 (by rw [(legs n _ _ a).1, (legs 0 _ _ a).1, R.fst_eq])))
    fun n => (genericAt_comp τ).2 ((genericAt_comp u).1 (genericAt_congr (R.successive n) fun i _ _ _ _ a => (legs i _ _ a).2.symm))
  have au (n) := agrees_legs (𝓜 := 𝓜) u (legs n)
  have aτ (n) := agrees_legs (𝓜 := 𝓜) (l := l n) (l' := (l n).map τ) τ fun _ _ _ _ => ⟨rfl, rfl⟩
  have same (a n) : ((z a 0).at' (X a n)).map u = z a n := Cyc.ext ((fr a 0).trans (fr a n).symm) ((cell a 0).trans (cell a n).symm) (hX a n)
  have bτ (a n) : ((z a 0).at' (τ (X a n))).IsBundle (atLegs 𝓜 ((l n).map τ)) (size 𝔾c Unit w) := by
    obtain ⟨Y⟩ : Nonempty (𝓜.v.Over (atLegs 𝓜 ((l n).map τ))) := inferInstance
    have inv {ι : Type} [Finite ι] (X : D.Sub ι) : τ (u.invOn (u X)) = τ X := by simp
    have := keeps a n _ fun i => Copy.keeps Y (σ := τ.compPartialFieldEmb u.invOn) (fun _ _ A c => by rw [← au n c, ← aτ n c]; exact inv _) (mem (a, n, i))
    rw [← same] at this; exact ⟨Y, inv (X a n) ▸ this⟩
  have lim : Bundles _ _ := fun a => isBundle_ultralimit 𝓜.flatExt_incl 𝒰 (bτ a)
  obtain ⟨w', bl, le⟩ := (lim.eventually.and (eventually_ge_atTop (size 𝔾c Unit w))).exists
  have t (a a') := (tendsto_pair n 𝒰 (y := z a 0) (z := z a' 0) (fun n => (bτ a n).mono le) (fun n => (bτ a' n).mono le) (bl a) (bl a') :).congr
    (f₂ := fun n => pair (atLegs 𝓜 (R.legs n)) e (z a n) (z a' n)) fun n => by
      rw [← same a n, ← same a' n]
      exact pair_eq_of_common (au n) (aτ n) (y := (z a 0).at' (X a n)) (z := (z a' 0).at' (X a' n)) (v := size 𝔾c Unit w)
        (by rw [same]; exact (b a n).mono le_size) (by rw [same]; exact (b a' n).mono le_size) (bτ a n) (bτ a' n)
  refine .trans (congrArg _ (Matrix.ext fun a a' => ?_)) (rank.det_mul (lim <| .inl ·) (lim <| .inr ·) (.of fun a i => if i.1 = a then c (p a) i.2 else 0)
    (.of fun i a => if i.1 = a then c' (q a) i.2 else 0))
  refine (tendsto_nhds_unique tendsto_const_nhds ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (t (.inl (a, i)) (.inr (a', j))).const_mul _).congr (eq · (p a) (q a')))).trans ?_
  rw [Finset.sum_comm]; simp [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, gram, mul_right_comm, 𝒰]

end Descent
end SteinbergForms
