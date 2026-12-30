import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.MatrixLimits
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Swaps

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Maass Equiv Set MatrixExtension Lin.Sub
open Moduli.Subcurve (turnHom)

variable {K L N H : Lin} [Tensor K] [Tensor L] [Sited N] [Sited H] {α ι : Type} [Finite α] [Finite ι] {R : Set Site} {s : Site} {g : Perm Site}

open Classical in
def concealAt (R : Set Site) : Site ↪ Site :=
  ⟨fun s => if s ∈ vis '' Rᶜ then s else hid s, fun s t => by dsimp only; split_ifs with a b b <;> grind [vis_apply_ne_hid_apply, hid.injective]⟩

@[simp] theorem concealAt_hid_eq_hid_hid : concealAt R (hid s) = hid (hid s) := ite_eq_right (by simp)

open Classical in
@[simp] theorem concealAt_vis_eq_ite : concealAt R (vis s) = if s ∈ R then hid (vis s) else vis s := by simp [concealAt]

def conceal (R : Set Site) : Emb (MatrixExtension K) (MatrixExtension K) := up.comp ((shift (concealAt R)).comp down)

@[simp] theorem map_conceal (e : SitedFieldEmbedding K L) (X : (MatrixExtension K).Sub ι) : MatrixExtension.map e (conceal R X) = conceal R (MatrixExtension.map e X) := by
  simp [conceal, MatrixExtension.map_apply]

theorem conceal_perm (f : ∀ s ∈ R, g s = s) (X : (MatrixExtension K).Sub ι) : conceal R (perm g X) = perm g (conceal R X) := by
  simp only [conceal, Emb.comp_apply, down_perm, ← up_perm]
  refine congrArg (up ·) (shift_perm (fun s => ?_) _)
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := mem_range_vis_or_mem_range_hid s
  · by_cases m : s ∈ R
    · simp [m, f]
    · simp [m, show g s ∉ R from fun k => m (g.injective (f _ k) ▸ k)]
  · simp

theorem conceal_scalar {X : K.Sub ι} (o : On Rᶜ X) : conceal R (scalar K X) = scalar K X := by
  simp only [conceal, Emb.comp_apply, scalar_apply, down_up]
  rw [(isShift _).eq (g := 1) (on_shift vis o) (by simp +contextual), perm_one]

theorem constantPiece_conceal (X : (MatrixExtension K).Sub ι) : On (range (concealAt R)) (down (conceal R X)) := by
  simpa [conceal] using on_shift (concealAt R) (on_univ (down X))

theorem exists_hidden (φ : SitedFieldEmbedding N (MatrixExtension L)) (c : R.Countable) {i : SitedFieldEmbedding N H} {b} (h : Hides R i b) : ∃ τ : SitedFieldEmbedding H (MatrixExtension L),
    (∀ {ι : Type} [Finite ι] (X : N.Sub ι), τ (b X) = conceal R (φ X)) ∧ ∀ {ι : Type} [Finite ι] {X : N.Sub ι} {A}, φ X = scalar L A → τ (i X) = scalar L A := by
  have inv {ι : Type} [Finite ι] (Y : N.Sub ι) : (b.toPartialRankEmbedding ⊤).symm (b Y) = Y := (b.toPartialRankEmbedding ⊤).symm_apply_apply trivial
  have m ⦃ι : Type⦄ [Finite ι] ⦃X : H.Sub ι⦄ (x : On Rᶜ X) : (b.toPartialRankEmbedding ⊤).range ((Emb.id H).toPartialRankEmbedding (On Rᶜ) X) := (h.onto x).imp fun _ e => ⟨trivial, e⟩
  have off {ι : Type} [Finite ι] (X : (MatrixExtension L).Sub ι) : On Rᶜ (conceal R X) := On.mono (up_down (conceal R X) ▸ on_up (constantPiece_conceal X)) <| by
    rintro s ⟨t, q⟩ r
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := mem_range_vis_or_mem_range_hid t
    · by_cases m : t ∈ R <;> simp_all
    · simp at q
  obtain ⟨τ, q⟩ := exists_fEmb_of_off c (((conceal R).comp φ.toEmb).compPEmb ((b.toPartialRankEmbedding ⊤).symm.comp _ m)) (fun _ => off _) fun x f => by
    obtain ⟨X, rfl⟩ := h.onto x
    simp only [Emb.compPEmb_apply, PartialRankEmbedding.comp_apply, Emb.toPEmb_apply, Emb.id_apply, ← h.map_perm X f, inv]; simp [conceal_perm f]
  have e {ι : Type} [Finite ι] (X : N.Sub ι) : τ (b X) = conceal R (φ X) := (q (h.on (by simp))).trans (congrArg (conceal R <| φ ·) (inv X))
  refine ⟨τ, e, fun {_ _ X A} a => ?_⟩
  obtain ⟨g, x⟩ := exists_on_compl c X
  replace a : φ (perm g X) = scalar L (perm g A) := by simp [a]
  have := e (perm g X); rw [h.off x, a, conceal_scalar ((scalar L).on_iff.1 (a ▸ φ.on x))] at this
  simpa using this

variable [Complete K] [IsRich K]

theorem exists_rescaled (e : SitedFieldEmbedding K L) (gen : HasGeneric K) (φ : SitedFieldEmbedding N (MatrixExtension L)) (S : Subquot N α) (hb : On ∅ S.bot) (ht : On ∅ S.top)
    (lb : ∃ A, φ S.bot = MatrixExtension.map e A) (lt : ∃ A, φ S.top = MatrixExtension.map e A) : letI := subquotSited S hb ht
    ∃ ψ : SitedFieldEmbedding S.lin (MatrixExtension L), (∀ {ι : Type} [Finite ι] {X : N.Sub ι} {A}, φ X = scalar L A → ψ (S.lax X) = scalar L A) ∧
      (∀ (X : N.Sub Unit) {A Θ}, IsPacking Θ → φ A = scalar L Θ → ψ (S.lax (turn A X)) = turn (scalar L Θ) (ψ (S.lax X))) ∧
      ∀ {ι : Type} [Finite ι] {X : N.Sub ι}, (∃ A, φ X = MatrixExtension.map e A) → ∃ A, ψ (S.lax X) = MatrixExtension.map e A := by
  let _ := subquotSited S hb ht
  obtain ⟨τ, o, hp, hs, low⟩ : ∃ τ : Emb N L, (∀ {ι : Type} [Finite ι] (X : N.Sub ι), On (range (concealAt ∅)) (τ X)) ∧
      (∀ {ι : Type} [Finite ι] (g : Perm Site) (X : N.Sub ι), τ (perm g X) = perm (g.viaEmbedding vis) (τ X)) ∧
      (∀ {ι : Type} [Finite ι] {X : N.Sub ι} {A}, φ X = scalar L A → τ X = shift vis A) ∧
      ∀ {ι : Type} [Finite ι] {X : N.Sub ι}, (∃ A, φ X = MatrixExtension.map e A) → ∃ A, e A = τ X :=
    ⟨down.comp ((conceal ∅).comp φ.toEmb), fun X => constantPiece_conceal _, by simp [conceal_perm],
      fun a => by simp only [Emb.comp_apply, a]; rw [conceal_scalar (by simp), scalar_apply, down_up],
      fun ⟨A, a⟩ => ⟨down (conceal ∅ A), by simp [a, conceal, MatrixExtension.map_apply]⟩⟩
  obtain ⟨B, eb⟩ := low lb; obtain ⟨T, et⟩ := low lt
  have s := S.size_pos
  obtain ⟨n, l⟩ := exists_nat_gt S.size⁻¹
  have n0 : (0 : ℝ) < n := (inv_pos.2 s).trans l
  obtain ⟨Q, oq, r⟩ : ∃ Q : K.Sub Unit, On (range (vis.trans hid)) Q ∧ Nat.card (Fin n) * rk (e Q) * S.size = 1 := by
    obtain ⟨Q, -, -, e⟩ := Class.Ample.exists_rk (P := (⊤ : Class K)) (t := S.size⁻¹ / n) ⟨⟨Class.closed_top, fun _ _ => id⟩, IsRich.out.packings⟩
      countable_empty (by positivity) ((div_le_one n0).2 l.le)
    exact ⟨shift _ Q, image_univ ▸ on_shift _ (on_univ Q), by rw [Emb.rk_eq, Emb.rk_eq, e, Nat.card_fin]; field_simp⟩
  have i {ι : Type} [Finite ι] (X : N.Sub ι) := On.indep_compl (o X) (On.mono (e.on oq) (by
    rintro _ ⟨s, rfl⟩ ⟨t, q⟩; obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := mem_range_vis_or_mem_range_hid t <;> simp at q))
  have hidden {X : N.Sub α} {A} (a : e A = τ X) (x : On ∅ X) : On (range vis)ᶜ ((A ⊓ Q.pow α).right (Fin n)) :=
    (On _).right ((On _).inf (e.on_iff.1 (on_of_fixed_via fun g => by rw [a, ← hp, On.fixed x (by simp)]))
      ((On _).pow (On.mono oq (by simp [range_subset_iff]))))
  obtain ⟨Ψ, oΨ, dom, ker, onto, func⟩ : ∃ Ψ : K.Sub (Fin n × α ⊕ Unit), On (range vis)ᶜ Ψ ∧ Ψ.map .fst = (T ⊓ Q.pow α).right _ ∧
      Ψ.comap .inl = (B ⊓ Q.pow α).right _ ∧ Ψ.map .snd = ⊤ ∧ Ψ.comap .inr = ⊥ := by
    obtain ⟨Ψ, e⟩ := gen.basis (X' := (B ⊓ Q.pow α).right (Fin n)) (X := (T ⊓ Q.pow α).right (Fin n))
      (by gcongr; exact e.le_iff.1 (eb ▸ et ▸ τ.mono S.lt.le)) (by
        simp only [rk_right, ← e.rk_eq (_ ⊓ _), Hom.map_inf, Lax.map_pow, eb, et, rk_inf_pow (i _), τ.rk_eq, ← r, Subquot.size]; ring)
    obtain ⟨A, la, a, x⟩ := On.exists_countable (hidden et ht)
    obtain ⟨B, lb, b, y⟩ := On.exists_countable (hidden eb hb)
    obtain ⟨U, u, z⟩ := exists_on Ψ
    obtain ⟨k, f, m⟩ := exists_hide (a.union b) u
    refine ⟨perm k Ψ, On.mono (On.image z k) ?_, ?_⟩
    · rintro _ v ⟨s, rfl⟩; exact union_subset la lb (m v).1 ⟨s, rfl⟩
    · simp only [← Hom.map_map, ← Hom.map_comap, e, On.fixed (On.inl x) f, On.fixed (On.inr y) f]; simp
  obtain ⟨ψ, q, le⟩ := Pieces.exists_emb τ S i r (Ψ := e Ψ) (by simpa [et] using congrArg (e ·) dom) (by simpa [eb] using congrArg (e ·) ker)
    (by simpa using congrArg (e ·) onto) (by simpa using congrArg (e ·) func)
  refine ⟨⟨up.comp ψ, fun g Y => ?_⟩, fun {ι _ X A} a => congrArg (up ·) ?_,
    fun X A Θ p a => (congrArg (up ·) ?_).trans (map_turn up.toHom ..), fun {ι _ X} a => ?_⟩
  · have : S.lift (perm g Y) = _ := lift_induce_perm S hb ht g Y
    simp only [Emb.comp_apply, ← up_perm, up.eq_iff, q, this, hp]
    simp [Pieces.copies, On.fixed (g := g.viaEmbedding _) (e.on oΨ) fun _ => via_off]
  · have free : Free X := free_of_fEmb φ (a ▸ free_scalar A)
    refine (eq_of_le_of_rk_le (le X (On.indep_compl (hs a ▸ image_univ ▸ on_shift _ (on_univ _)) (e.on oΨ))) (le_of_mul_le_mul_left ?_ s)).symm.trans (hs a)
    rw [ψ.rk_eq, τ.rk_eq, S.lax_apply, S.rk_induce, ← tens, ← tens, free (On.indep (on_univ _) ht (by simp)),
      free (On.indep (on_univ _) hb (by simp)), Subquot.size]; linarith
  · let t := turnHom (p.hom (shift vis).toHom)
    have fix {ι : Type} [Finite ι] {X : L.Sub ι} (o : On (range vis)ᶜ X) : t X = X :=
      (p.hom _).pack_left (On.indep_compl (image_univ ▸ on_shift vis (on_univ Θ)) o).symm
    have fix' {X : N.Sub α} (x : On ∅ X) := fix (X := τ X) (on_of_fixed_via fun g => by rw [← hp, On.fixed x (by simp)])
    have : τ (turn A X) = t (τ X) := by rw [map_turn, hs a]; rfl
    show _ = t _
    simp [q, Subquot.lax_apply, Subquot.lift_induce, Pieces.copies, fix' hb, fix' ht, fix (e.on oΨ), this, -map_turn]
  obtain ⟨A, a⟩ := low a
  exact ⟨up ((packAlong ι Ψ).relImage (Pieces.copies _ (A.left α ⊓ T.right ι ⊔ B.right ι))),
    by simp [MatrixExtension.map_apply, q, Subquot.lax_apply, Subquot.lift_induce, Pieces.copies, a, eb, et]⟩

variable [Complete L] [IsRich L] {e : SitedFieldEmbedding K L} {j : SitedFieldEmbedding L N}

omit [Complete K] [IsRich K] [Complete L] [IsRich L] in
theorem Chart.flat (U : Chart e j) : FlatExt U.k := .of_comp U.φ <| by
  convert (FlatExt.diagonal (FieldUltraproduct.ultra U.𝒰 fun _ => L)).flatExt_scalar_comp using 1; exact SitedFieldEmbedding.ext fun _ _ => U.scalar

variable (e) in
theorem exists_piece [Complete N] (flat : FlatExt j) (c : R.Countable) (S : Subquot N α) (ob : On R S.bot) (ot : On R S.top) :
    ∃ p : Piece j R S, ∀ U : Chart e j, U.has S.bot → U.has S.top → (∃ V : Chart e p.i, ∀ X, U.has X → V.has (p.χ X)) ∧
      ∀ {X Θ T}, U.has X → IsPacking Θ → On Rᶜ Θ → On T (turn (j Θ) X) → On T (turn (p.i Θ) (p.χ X)) := by
  obtain ⟨H, _, i, b, h⟩ := exists_hides N c
  have := complete_of_hides h c
  let Q : Subquot H α := ⟨b S.bot, b S.top, by simpa [lt_iff_le_not_ge] using S.lt⟩
  have hb : On ∅ Q.bot := h.on (On.inl ob)
  have ht : On ∅ Q.top := h.on (On.inl ot)
  have size : S.size = Q.size := by simp [Subquot.size, Q]
  let _ := subquotSited Q hb ht
  obtain ⟨k, f, ek⟩ := FlatTheory.subquot Q hb ht IsRich.out (FlatTheory.hides flat c h)
  have lp {ι : Type} [Finite ι] (g) (Y : Q.lin.Sub ι) : Q.lift (perm g Y) = perm g (Q.lift Y) := lift_induce_perm Q hb ht g Y
  have mp {ι : Type} [Finite ι] (g) (X : H.Sub ι) : Q.lax (perm g X) = perm g (Q.lax X) :=
    Q.lift_inj.1 (by rw [lp]; simp [Q.lax_apply, Q.lift_induce, On.fixed hb, On.fixed ht])
  have r (X : N.Sub Unit) (Z : N.Sub α) : rk ((b X).pow α ⊓ b Z) = rk (X.pow α ⊓ Z) := by rw [← b.rk_eq (_ ⊓ _)]; simp
  have rχ (X : N.Sub Unit) : S.size * rk (Q.lax (b X)) = rk (X.pow α ⊓ S.top) - rk (X.pow α ⊓ S.bot) := by
    rw [size, ← r, ← r]; simpa [Nullstellensatz.DeFinettiTheory.above, reindex_right_unit] using rk_lax_inf Q (b X) ⊤
  obtain ⟨χ, q⟩ : ∃ χ : Flag.Map (N.Sub Unit) (Q.lin.Sub Unit), ∀ X, χ X = Q.lax (b X) := by
    refine ⟨⟨fun X => Q.lax (b X), fun _ _ l => Q.lax.mono (b.mono l), by simp, by simp, S.size⁻¹ * Nat.card α, fun X Y l => ?_⟩, fun _ => rfl⟩
    have l' : X.pow α ≤ Y.pow α := by gcongr
    have := Flag.rectangle l' (le_top (a := S.top)); simp only [inf_top_eq, rk_pow] at this
    rw [mul_assoc, le_inv_mul_iff₀ S.size_pos]; linarith [rχ X, rχ Y, rk_mono (inf_le_inf_right S.bot l')]
  refine ⟨⟨Q.lin, k, f, Q.lax.comp i.toLax, χ, by simp [ek], by simp [mp], fun {ι _ X} o => ?_, by simp +contextual [q, h.off],
    fun X f => by simp [q, h.map_perm X f, mp], fun o => ?_, fun X => q X ▸ rχ X, fun {T Y} t d y => ?_⟩, fun U ⟨A, A', hA, qA⟩ ⟨B, B', hB, qB⟩ => ?_⟩
  · rw [size, ← b.rk_eq, ← b.rk_eq (X.tens _)]; refine (Q.rk_induce _).trans ?_
    simp [tens, h.off o, Q]
  · obtain ⟨U, l, u, o⟩ := h.on o
    exact ⟨U, l, u, fun g f => by simp [q, ← mp, o g f]⟩
  · obtain ⟨U, l, u, y⟩ := On.exists_countable y
    replace y : On U (Nullstellensatz.DeFinettiTheory.above Q Y) := (On U).reindex ((on_iff u).2 fun k f => by rw [← lp, On.fixed y f])
    obtain ⟨g, fix, off⟩ := exists_copy t u (c.union t) (disjoint_compl_right.mono_right l)
    rw [Set.disjoint_union_left] at off
    obtain ⟨Z, z⟩ := h.onto (On.compl (On.image y g) off.1)
    refine ⟨Z, On.compl ((h.on_iff c).1 (z ▸ On.image y g)) (d.symm.union_right off.2), b.le_iff.1 ?_, b.le_iff.1 ?_, fun X x => ?_⟩
    · rw [z]; exact (On.fixed hb (by simp)).ge.trans ((perm g).mono ((reindex_right_unit _).ge.trans (Lin.Sub.comap_mono _ (Q.le_lift Y))))
    · rw [z]; exact le_trans ((perm g).mono ((Lin.Sub.comap_mono _ (Q.lift_le Y)).trans (reindex_right_unit _).le)) (On.fixed ht (by simp)).le
    rw [q, size, ← r, ← r, z]; refine (rk_lax_inf Q (b X) Y).trans ?_
    rw [← (perm g).rk_eq (_ ⊓ Nullstellensatz.DeFinettiTheory.above Q Y)]; simp [On.fixed (h.on x) fix, Q]
  obtain ⟨H₀, _, i₀, b₀, h₀⟩ := exists_hides U.F c
  obtain ⟨τ, t⟩ := Remote.DeFinettiTheory.exists_fEmb_hides U.σ c h₀ h
  let Q₀ : Subquot H₀ α := ⟨b₀ A, b₀ B, by simpa [lt_iff_le_not_ge, ← hA, ← hB] using S.lt⟩
  have hb₀ : On ∅ Q₀.bot := h₀.on (On.inl (U.σ.on_iff.1 (hA ▸ ob)))
  have ht₀ : On ∅ Q₀.top := h₀.on (On.inl (U.σ.on_iff.1 (hB ▸ ot)))
  let _ := subquotSited Q₀ hb₀ ht₀
  have lp₀ {ι : Type} [Finite ι] (g) (Y : Q₀.lin.Sub ι) : Q₀.lift (perm g Y) = perm g (Q₀.lift Y) := lift_induce_perm Q₀ hb₀ ht₀ g Y
  obtain ⟨k₀, -, e₀⟩ := FlatTheory.subquot Q₀ hb₀ ht₀ IsRich.out (FlatTheory.hides U.flat c h₀)
  obtain ⟨φ, φb, φi⟩ := exists_hidden U.φ c h₀
  have low {ι : Type} [Finite ι] {X : U.F.Sub ι} {A} (h : U.φ X = MatrixExtension.map (e.upow U.𝒰) A) : ∃ A, φ (b₀ X) = MatrixExtension.map (e.upow U.𝒰) A :=
    ⟨conceal R A, by simp [φb, h]⟩
  obtain ⟨ψ, ψs, ψt, ψl⟩ := exists_rescaled (e.upow U.𝒰) ((FieldUltraproduct.ultra ..).hasGeneric fun _ => IsRich.out) φ Q₀ hb₀ ht₀ (low qA) (low qB)
  have tb : τ Q₀.bot = Q.bot := by simp [Q₀, Q, t, hA]
  have tt : τ Q₀.top = Q.top := by simp [Q₀, Q, t, hB]
  obtain ⟨σ, s⟩ := Remote.DeFinettiTheory.exists_emb_subquot τ.toEmb Q₀ Q tb tt
  have l {ι : Type} [Finite ι] (X : H₀.Sub ι) : σ (Q₀.lax X) = Q.lax (τ X) :=
    Q.lift_inj.1 (by rw [s]; simp [Subquot.lax_apply, Subquot.lift_induce, tb, tt])
  refine ⟨⟨⟨Q₀.lin, k₀, ⟨σ, fun g Y => Q.lift_inj.1 (by rw [s, lp, lp₀, s]; simp)⟩, fun X => by simp [e₀, l, t, U.comm, ek], U.𝒰, ψ,
    fun X => (congrArg (ψ ·) (e₀ X)).trans (ψs (φi (U.scalar X)))⟩,
    fun _ ⟨X, _, x, y⟩ => ⟨Q₀.lax (b₀ X), (ψl (low y)).imp fun _ z => ⟨by simp [l, t, x, q], z⟩⟩⟩, fun {X Θ T} ⟨Y, _, y, _⟩ p off o => ?_⟩
  have : Q₀.lax (b₀ (turn (U.k Θ) Y)) = turn (Q₀.lax (i₀ (U.k Θ))) (Q₀.lax (b₀ Y)) := ψ.eq_iff.1 <| by
    rw [map_turn, h₀.off (U.k.on off), ψt _ (p.hom _) (φi (U.scalar Θ)), map_turn, ψs (φi (U.scalar Θ))]
  replace this : Q.lax (b (turn (j Θ) X)) = turn (k Θ) (χ X) := by simpa [l, t, y, q, U.comm, ek] using congrArg (σ ·) this
  obtain ⟨V, l, v, o⟩ := h.on (On.inr o)
  exact this ▸ ⟨V, l, v, fun g f => by rw [← mp, o g f]⟩

end RankTwoForms.Algebraicity₂.DeFinettiTheory
