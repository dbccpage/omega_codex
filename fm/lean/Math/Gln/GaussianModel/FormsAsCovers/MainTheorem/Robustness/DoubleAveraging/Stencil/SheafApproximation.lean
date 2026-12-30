import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.StencilRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.Ratios

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od late norm_hom)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (lift berth relationSites spare)

set_option maxHeartbeats 800000

variable {K Λ Ω R₂ ι κ : Type} [OpField K] [OpField R₂] [Ring Λ] [Fintype Ω] [Fintype ι] [Fintype κ] {G : Gauge Λ} {d k : ℕ} [NeZero d] {X : Polarised K Unit d}
  {M : Presentation X.Lim Λ k} {A B : Set (Row X.Lim k Ω)} {C : Bool → Set (Row X.Lim k Ω)} {𝔞 : Set (ℚ × X.Lim)} {a t T : ℚ} {μ μ₁ : ScaledLengthModel X} {F : Set (Letter X.Lim)} {ν δ ε : ℝ}

def Lists (𝔞 : Set (ℚ × X.Lim)) (A : Set (Row X.Lim k Ω)) : Prop := ∀ r ∈ A, ∀ ω i, (r.deg, od (r.q ω i)) ∈ 𝔞

omit [Fintype Ω] [NeZero d] in
theorem Lists.mono {𝔟} (h : Lists 𝔞 B) (a : 𝔞 ⊆ 𝔟) (b : A ⊆ B) : Lists 𝔟 A := fun r m ω i => a (h r (b m) ω i)

namespace Lists

variable (h : Lists μ.𝓡.all A)
include h
omit [Fintype Ω]

theorem fixed : spans M (placed μ) A t ≤ LinearMap.eqLocus (entrywise Ω M (placed μ t t 1)) .id := iSup₂_le fun r m => by
  rintro _ ⟨ξ, -, rfl⟩
  exact funext fun ω => (Layer.lin_left ..).trans (by simp only [← map_mul, fun i => μ.is.isRep.one_mul (Graded.mem_sub (h r m ω i) t)]; rfl)

theorem free (z) : spans M (placed μ) A t ≤ (spans M (placed μ) A t).comap (entrywise Ω M (moveConsts ySites z)) := iSup₂_le fun r m => by
  have off (ω i) := model_off (ζ := even) (a := t - r.deg) (b := t) (s := od (r.q ω i)) μ (Graded.mem_sub (h r m ω i) t) (off_of (J := odd) (by simp) _)
  exact (flat_stable M r.src (z := fun ω i => placed μ (t - r.deg) t (od (r.q ω i))) (ySites_off z) fun ω i =>
    sites_commute (off ω i) (Nominal.lies z.1) fun s k => (k ⟨s, rfl⟩).elim).trans (Submodule.comap_mono (le_spans (π := placed μ) (t := t) m))

theorem stable {s} (k : s ∈ μ.𝓡.sec (t - a)) : spans M (placed μ) A a ≤ (spans M (placed μ) A t).comap (entrywise Ω M (placed μ a t (ev s))) := iSup₂_le fun r m => by
  rintro _ ⟨ξ, mξ, rfl⟩
  have k' : s ∈ μ.𝓡.sec (t - r.deg - (a - r.deg)) := by rwa [sub_sub_sub_cancel_right]
  refine le_spans m ⟨_, isShut_const_elim M r.src (c := placed μ (a - r.deg) (t - r.deg) (ev s)) ((QuaternionForms.lies_move _ (Layer.model_ev μ.is μ.full k')).mono ?_) ξ mξ,
    funext fun ω => (Layer.lin_right ..).symm.trans (.trans ?_ (Layer.lin_left ..).symm)⟩
  · rintro _ ⟨s, m, rfl⟩ ⟨t, e⟩; exact m ⟨t, xSites.injective ((xSites_shared t).trans e)⟩
  refine congrArg (lin M.const · ξ) (funext fun i => ?_)
  dsimp only [placed]
  rw [← map_mul (moveConsts xSites), ← map_mul (moveConsts xSites), ← μ.is.isRep.mul (s' := ev s) (Graded.mem_sub (h r m ω i) t) (μ.full.move even k'),
    ← μ.is.isRep.mul (s := ev s) (μ.full.move even k) (Graded.mem_sub (h r m ω i) a), Grand.Variety.commute_evenEmbedding_oddEmbedding]

end Lists

variable (M G B C F T) in
structure IsPlaced (μ₁ : ScaledLengthModel X) (Rel : ℚ → Submodule Λ (Ω → M.W)) (δ S : ℝ≥0∞) : Prop where
  sub : ∀ t ≤ T, Rel t ≤ spans M (placed μ₁) B t
  flat : ∃ (ι : Type) (_ : Fintype ι) (src : ι → _) (z : ι → Ω → Fin k → _), Rel T = ⨆ n, flat M (src n) fun ω i => moveConsts xSites (z n ω i)
  joined : ∀ p ∈ F, Joined G (fun a b s => entrywise Ω M (placed μ₁ a b (ev s))) (spans M (placed μ₁) B) (fun j => spans M (placed μ₁) (C j)) Rel δ p
  size : ∑ j, G (spans M (placed μ₁) B T) (spans M (placed μ₁) (C j) T) ≤ S

variable (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (fits : ∀ j, (Formal.mk 0 B (C j)).Fits (sections _) 0)

include fin fits in
theorem exists_isPlaced (h : AreAlike M G B C F ν δ) (count : F.Countable) (ne : F.Nonempty) (low : ∀ p ∈ F, p.src ≤ T ∧ p.tgt = T) : ∃ 𝔞 ⊆ (sections X.Lim).all, 𝔞.Countable ∧
    (∀ j, Lists 𝔞 (B ∪ C j)) ∧ ∀ μ₁ : ScaledLengthModel X, 𝔞 ⊆ μ₁.𝓡.all → μ₁.ν = ν → T ≤ μ₁.τ →
      ∃ Rel, IsPlaced G M B C T F μ₁ Rel (.ofReal (ν * δ)) (.ofReal (ν * ∑ j, (Formal.mk 0 B (C j)).len M G T)) := by
  obtain ⟨μ, Rel, rfl, rows, rel, h⟩ := h
  let 𝔞 := (fun p : Letter _ => (p.tgt - p.src, ev p.val)) '' F ∪ ⋃ (j) (r ∈ B ∪ C j), range fun p : Ω × Fin k => (r.deg, od (r.q p.1 p.2))
  have sub : 𝔞 ⊆ μ.𝓡.all := union_subset (image_subset_iff.2 fun p m => μ.full.move _ (h p m).1)
    (iUnion_subset fun j => iUnion₂_subset fun r m => range_subset_iff.2 fun _ => μ.full.move _ (rows j r m ..))
  have few : 𝔞.Countable := (count.image _).union (countable_iUnion fun j => (fits j).finite.countable.biUnion fun _ _ => countable_range _)
  have lists (j) : Lists 𝔞 (B ∪ C j) := fun r m ω i => .inr (mem_iUnion_of_mem j (mem_iUnion₂_of_mem m ⟨(ω, i), rfl⟩))
  have top : T ≤ μ.τ := ne.elim fun p m => (low p m).2 ▸ (h p m).2.2.1
  refine ⟨𝔞, sub.trans (Graded.le_iff.1 μ.is.le), few, lists, fun μ₁ sub₁ same top₁ => ?_⟩
  obtain ⟨u, off, eq, flat⟩ := exists_placed M μ μ₁ same.symm few sub sub₁ top top₁ (rel T).1
  have key {A : Set (Row _ k Ω)} (l : Lists 𝔞 A) (t) (le : t ≤ T) : (spans M μ.π A t).map (entrywise Ω M (u t)) = spans M (placed μ₁) A t := by
    simp only [Submodule.map_iSup]
    refine biSup_congr fun r m => (map_lin ..).trans (.trans ?_ (lin_unit M (isShut_const_elim M _) _ (off (t - r.deg))))
    simp only [fun ω i => eq _ (l r m ω i) t le]
  have gen := key ((lists true).mono le_rfl subset_union_left)
  have bot (j) := key ((lists j).mono le_rfl subset_union_right)
  refine ⟨fun t => (Rel t).map (entrywise Ω M (u t)), fun t l => (Submodule.map_mono (rel t).2).trans (gen t l).le, flat, fun p m =>
    joined_map (h p m).2.2.2 _ ((Module.End.isUnit_iff _).1 ((u _).isUnit.map _)).1 (low p m).1 (low p m).2.le gen bot ?_, ?_⟩
  · simpa only [sub_sub_cancel, map_mul] using congrArg (entrywise Ω M) (eq _ (.inl ⟨p, m, rfl⟩) _ (low p m).2.le)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg μ.pos.le (len_nonneg fin (fits j).gen (fits j).rel)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← gen T le_rfl, ← bot j T le_rfl, ← Formal.gauge_eq fin (fits j).finite.countable μ (rows j) ((sub_zero T).trans_le top)]
  dsimp only; rw [sub_zero]; exact G.map_le ..

variable {y x : X.Lim →ₒ R₂} {𝓢 : Graded (ℚ × ℚ) R₂} {Φ : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim}

theorem Splits.plain (h : Splits y x 𝓢 Φ μ₁ 𝔞) (M : Presentation X.Lim Λ k) (μ : ScaledLengthModel X) (T) (one : (0, 1) ∈ 𝔞) (few : A.Finite) (l : Lists 𝔞 A) : letI B := Second.boxed x Φ T A {(0, 1)}
    RowsIn μ.𝓡 B ∧ ∀ t, spans M μ.π B t = (spans M (placed μ₁) A T).map (entrywise Ω M (moveConsts ySites (μ.π t t 1))) := by
  have := h.boxed (T := T) (D' := 0) (c := fun _ => 1) M μ (fun _ : Unit => μ.𝓡.one_mem) (by simpa) le_rfl few l
  simp only [eqn, map_one, Fintype.sum_unique, mul_one, sub_zero] at this
  refine this.imp_right fun e t => ?_
  refine (e t).trans ((Submodule.map_comp ..).trans (congrArg _ (SetLike.coe_injective (EqOn.image_eq_self fun _ m => (l.mono h.sub le_rfl).fixed m))))

theorem IsPlaced.exists_rows {Rel δ S} (h : IsPlaced G M B C T F μ₁ Rel δ S) (μ : ScaledLengthModel X) : ∃ A, RowsIn μ.𝓡 A ∧ (∀ r ∈ A, r.deg = 0) ∧
    ∀ t, spans M μ.π A t = (Rel T).map (entrywise Ω M (moveConsts ySites (μ.π t t 1))) := by
  obtain ⟨ι, _, src, z, e⟩ := h.flat
  have this (n ω i) : ∃ s ∈ μ.𝓡.sec 0, ∀ t, μ.π (t - 0) t (od s) = moveConsts ySites (μ.π t t 1) * moveConsts xSites (z n ω i) :=
    ⟨_, (entry_eq μ (fun _ : Unit => μ.𝓡.one_mem) fun _ => z n ω i).imp_right fun e t => (e t).trans (by rw [Fintype.sum_unique, sub_zero])⟩
  choose s m eq using this
  refine ⟨range fun n => ⟨src n, 0, s n⟩, ⟨⟨finite_range _, forall_mem_range.2 fun n => ⟨le_rfl, fun _ _ => Graded.mem_of_le μ.is.le (m ..)⟩⟩, forall_mem_range.2 m⟩,
    forall_mem_range.2 fun _ => rfl, fun t => ?_⟩
  rw [e, Submodule.map_iSup, spans, iSup_range]
  exact iSup_congr fun n => .trans (by simp only [Row.span, eq]) (map_lin ..).symm

omit [Fintype Ω] [NeZero d] in
theorem IsPlaced.rel {Rel δ S} (h : IsPlaced G M B C T F μ₁ Rel δ S) (z : consts X.Lim) (l : Lies (range tripleEvenEmbedding)ᶜ z.1) : Rel T ≤ (Rel T).comap (entrywise Ω M (moveConsts ySites z)) := by
  obtain ⟨ι, _, src, _, e⟩ := h.flat
  rw [e]
  exact iSup_le fun n => (flat_stable M _ (ySites_off z) fun _ _ => sites_commute (Nominal.lies _) l fun s _ k => k ⟨s, rfl⟩).trans (Submodule.comap_mono (le_iSup_of_le n le_rfl))

variable [Nonempty κ] {D : ι → ℚ × ℚ} {q c : ι → κ → X.Lim} {𝓓 : Finset ℚ} (pD : ∀ r, 0 ≤ D r) (mq : ∀ r l, q r l ∈ μ.𝓡.sec (D r).1) (top : ∀ t ∈ 𝓓, t ≤ μ.τ)
include pD mq top

variable (T D c) in
def alphabet (ℒ : Finset (consts X.Lim)) : Set (Letter X.Lim) := (fun l : consts X.Lim => ⟨T, T, l⟩) '' ℒ ∪ range fun p : ι × κ => ⟨T - (D p.1).2, T, c p.1 p.2⟩

include fin fits in
theorem IsPlaced.taut {ℒ Rel δ S u σ} {N : ℕ} {e : ℝ} (p : IsPlaced G M B C T (alphabet T D c ℒ) μ₁ Rel δ S) (h : Splits y x 𝓢 Φ μ₁ 𝔞) (one : (0, 1) ∈ 𝔞) (unit : 1 ∈ ℒ)
    (lists : ∀ j, Lists 𝔞 (B ∪ C j)) (has : ∀ r l, (((D r).1, q r l) ∈ 𝔞 ∧ ((D r).2, ev (c r l)) ∈ 𝔞) ∧ ((D r).2, c r l) ∈ 𝔞)
    (decided : ∀ t ∈ 𝓓, ∀ r l, ∀ ⦃act⦄ ⦃U L Z A : Submodule Λ (Ω → M.W)⦄, IsRig G tripleEvenEmbedding ℒ act U L Z A δ → G (A.map (act (μ.π (t - (D r).1) t (q r l)))) A ≤ .ofReal ε * G U Z + N * δ)
    (taut : IsTaut M G 𝓓 u σ) (pu : 0 ≤ u) (pe : 0 ≤ e) (small : Fintype.card ι * (δ + Fintype.card κ * (δ + (.ofReal ε * S + N * δ))) + δ ≤ .ofReal (μ.ν * e)) :
    letI P j := smear x Φ T (range fun r => (D r, eqn y x (q r) (c r))) ⟨0, B, C j⟩; |σ (P true) - σ (P false)| ≤ 𝓓.card * (12 * e) := by
  have lB := (lists true).mono le_rfl subset_union_left
  have lC (j) := (lists j).mono le_rfl subset_union_right
  have gen := h.plain M μ T one (fits true).gen.1 lB
  have rel (j) := h.plain M μ T one (fits j).rel.1 (lC j)
  have eqs (r) := h.boxed (T := T) M μ (mq r) (has r · |>.1) (pD r).1 (fits true).gen.1 lB
  replace lB := lB.mono h.sub le_rfl; replace lC (j) := (lC j).mono h.sub le_rfl
  obtain ⟨A, rows, zero, link⟩ := p.exists_rows μ
  have union : Second.boxed x Φ T B (range fun r => (D r, eqn y x (q r) (c r))) = ⋃ r, Second.boxed x Φ T B {(D r, eqn y x (q r) (c r))} := by
    simp only [Second.boxed, ← image2_iUnion_right, iUnion_singleton_eq_range]
  simp only [smear, productSubquotient, sub_zero, union]
  refine taut.link fin pu top pe gen.1 rows (fun j => (rel j).1.union ⟨rows_iUnion (eqs · |>.1.1), fun z m => (mem_iUnion.1 m).elim fun r => (eqs r).1.2 z⟩)
    (by rintro r (⟨_, _, _, rfl, rfl⟩ | m); exacts [rfl, zero r m]) fun t mt => ?_
  have base := p.joined _ (.inl ⟨1, unit, rfl⟩)
  have coeff (r l) := p.joined _ (.inr ⟨(r, l), rfl⟩)
  have rig := joined_rig (act := (entrywise Ω M).comp (moveConsts ySites)) unit (fun l m => p.joined _ (.inl ⟨l, m, rfl⟩)) lB.free (lC · |>.free) p.rel (p.sub T le_rfl) (gauge_ne_top fin)
    fun l _ ξ m => by
      rw [placed, show μ₁.π T T (ev l) = moveConsts even (moveConsts even l) * μ₁.π T T 1 from Subtype.ext (μ₁.is.const (moveConsts even l).2 (μ₁.full _ (moveConsts even l).2) T), map_mul, map_mul,
        Module.End.mul_apply, show entrywise Ω M _ ξ = ξ from lB.fixed m, RingHom.comp_apply]
      simp only [moveC_moveC]; congr 4; ext; simp
  rw [link, gen.2]
  refine ⟨Submodule.map_mono (p.sub T le_rfl), fun j => ?_⟩
  rw [spans_union, spans_union, (rel j).2, (rel !j).2, show spans M μ.π (⋃ r, _) t = _ from (iSup_iUnion ..).trans (iSup_congr (eqs · |>.2 t))]
  refine ⟨le_trans (le_add_left ((G.anti_right ((Submodule.map_sup ..).trans_le (sup_le_sup_left le_sup_left _))).trans ((G.map_le ..).trans (base.total j)))) small, le_trans ?_ small⟩
  refine cut_single base coeff j (fun r => (coeff r (Classical.arbitrary _)).total j) (fun r l => (lC j).stable (Graded.mem_sub (h.sub (has r l).2) T))
    (fun r => p.sub _ (sub_le_self _ (pD r).2)) (p.rel _ (model_off μ (μ.𝓡.one_mem' t) (.of_fixed smul_one))) ((lC j).free _) (fun _ _ => (lC j).free _)
    (by rw [← map_mul, ← map_mul, μ.is.isRep.one_mul (μ.𝓡.one_mem' t)]) (fun r l => by rw [← map_mul, ← map_mul, μ.is.isRep.one_mul (Graded.mem_sub (p := (_, _)) (mq r l) t)])
    fun r l => (decided t mt r l rig).trans ?_
  gcongr
  exact (Fixed.le_of_sup G le_rfl).trans ((G.inf_le_add ..).trans ((Fintype.sum_bool _).ge.trans p.size))

variable (y x T) in
theorem exists_alphabet (mc : ∀ r l, c r l ∈ (sections _).sec (D r).2) (pε : 0 ≤ ε) (decided : ∀ t ∈ 𝓓, ∀ r l, Decided tripleEvenEmbedding (μ.π (t - (D r).1) t (q r l)) ε) :
    ∃ F ⊆ (sections X.Lim).letters, F.Finite ∧ (∀ p ∈ F, p.tgt = T) ∧ ∃ N : ℕ, ∀ ⦃Λ Ω : Type⦄ [Ring Λ] [Fintype Ω] ⦃k G⦄ ⦃M : Presentation X.Lim Λ k⦄ ⦃B : Set (Row _ k Ω)⦄ ⦃C ν δ⦄,
      Gauge.of G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞ → (∀ j, (Formal.mk 0 B (C j)).Fits (sections _) 0) → 0 ≤ δ → AreAlike M G B C F ν δ → ∃ 𝔞 ⊆ (sections X.Lim).all, 𝔞.Countable ∧
      ∀ ⦃𝓢 Φ μ₁⦄, Splits y x 𝓢 Φ μ₁ 𝔞 → μ₁.ν = ν → T ≤ μ₁.τ → ∀ u ≥ 0, ∀ σ, IsTaut M G 𝓓 u σ → letI P j := smear x Φ T (range fun r => (D r, eqn y x (q r) (c r))) ⟨0, B, C j⟩
        |σ (P true) - σ (P false)| ≤ ν * (𝓓.card * 12 / μ.ν * Fintype.card ι * Fintype.card κ * ε * ∑ j, (Formal.mk 0 B (C j)).len M G T + N * δ) := by
  choose n all using fun p : 𝓓 × ι × κ => (decided _ p.1.2 p.2.1 p.2.2).2
  obtain ⟨N, big⟩ := Finite.exists_le n
  obtain ⟨ℒ, unit, all⟩ := ((eventually_ge_atTop {1}).and (eventually_all.2 all)).exists
  replace unit := Finset.singleton_subset_iff.1 unit
  have finite : (alphabet T D c ℒ).Finite := (ℒ.finite_toSet.image _).union (finite_range _)
  have low : ∀ p ∈ alphabet T D c ℒ, p.src ≤ T ∧ p.tgt = T := by rintro _ (⟨l, -, rfl⟩ | ⟨p, rfl⟩); exacts [⟨le_rfl, rfl⟩, ⟨sub_le_self _ (pD _).2, rfl⟩]
  obtain ⟨N', large⟩ := exists_nat_ge (𝓓.card * 12 / μ.ν * (Fintype.card ι * (1 + Fintype.card κ * (1 + N)) + 1))
  refine ⟨_, ?_, finite, (low · · |>.2), N', fun Λ Ω _ _ k G M B C ν δ fin fits pδ alike => ?_⟩
  · rintro _ (⟨l, -, rfl⟩ | ⟨p, rfl⟩)
    exacts [show l.1 ∈ (sections _).sec (T - T) from sub_self T ▸ full_sections _ l.2, Graded.mem_sub (𝓡 := sections X.Lim) (p := ((D p.1).2, c p.1 p.2)) (mc p.1 p.2) T]
  obtain ⟨𝔞, sub, count, lists, place⟩ := exists_isPlaced fin fits alike finite.countable ⟨_, .inl ⟨1, unit, rfl⟩⟩ low
  refine ⟨insert (0, 1) (⋃ (r) (l), {((D r).1, q r l), ((D r).2, ev (c r l)), ((D r).2, c r l)}) ∪ 𝔞, union_subset (insert_subset (sections X.Lim).one_mem (iUnion₂_subset fun r l => ?_)) sub,
    ((countable_iUnion fun _ => countable_iUnion fun _ => by simp).insert _).union count, fun 𝓢 Φ μ₁ h same le u pu σ taut => ?_⟩
  · rintro _ (rfl | rfl | rfl); exacts [Graded.mem_of_le μ.is.le (mq r l), Image.move_mem _ (mc r l), mc r l]
  obtain ⟨Rel, p⟩ := place μ₁ (subset_union_right.trans h.sub) same le
  have pS := Finset.sum_nonneg (s := .univ) fun j _ => len_nonneg (e := 0) (t := T) fin (fits j).gen (fits j).rel
  dsimp only at pS
  generalize ∑ j, (Formal.mk 0 B (C j)).len M G T = S at p pS
  have pν := same ▸ μ₁.pos; have pμ := μ.pos
  refine (p.taut (ε := ε) (N := N) (e := (Fintype.card ι * (ν * δ + Fintype.card κ * (ν * δ + (ε * (ν * S) + N * (ν * δ)))) + ν * δ) / μ.ν) fin fits pD mq top h (.inl (.inl rfl)) unit
    (fun j => (lists j).mono subset_union_right le_rfl) (fun r l => by refine ⟨⟨?_, ?_⟩, ?_⟩ <;> exact .inl (.inr (mem_iUnion₂.2 ⟨r, l, by simp⟩)))
    (fun t m r l _ _ _ _ _ rig => (all (⟨t, m⟩, r, l) rig).trans (by grw [big])) taut pu (by positivity) ?_).trans (by linear_combination ν * δ * large)
  rw [mul_div_cancel₀ _ pμ.ne', ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)]
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal, le_rfl]

end FormsAsCovers.Summit.Robustness.Second.Stencils
