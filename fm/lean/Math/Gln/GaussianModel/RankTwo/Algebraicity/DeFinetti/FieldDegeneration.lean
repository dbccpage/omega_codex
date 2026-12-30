import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.DirectSums
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.WeakCompactness

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Lin.Sub Set Filter Topology
open Remote (Summand)

variable {K F Ω M : Lin} [Tensor K] [Tensor F] [Tensor Ω] [Tensor M] {ι κ : Type} [Finite ι] [Finite κ]

theorem isClosed_le_comap {X : Type*} [TopologicalSpace X] {y : X → GaussianFoundations.Flag (M.Sub ι)} {z : X → GaussianFoundations.Flag (M.Sub κ)} (a : Continuous y)
    (b : Continuous z) (f : Mat ι κ) : IsClosed {x | ∀ t, y x t ≤ (z x t).comap f} := isClosed_of_closure_subset fun x m t => by
  refine ge_of_tendsto ((continuous_comap f).tendsto _ |>.comp ((z x).tendsto_lt t)) (eventually_nhdsWithin_of_forall fun s (l : s < t) => ?_)
  obtain ⟨u, l, k⟩ := exists_between l
  have := closure_minimal (t := {x' | exc (y x t) ((z x s).comap f) ≤ dist (y x) (y x') / (t - u) + dist (z x') (z x) / (u - s)})
    (fun x' (h : ∀ t, _) => ?_) (isClosed_le continuous_const (by fun_prop)) m
  · exact excess_eq_zero₂.1 (le_antisymm (by simpa using this) (exc_nonneg ..))
  obtain ⟨v, p, a⟩ := exists_dist_step_le (y x) (y x') k
  obtain ⟨w, q, b⟩ := exists_dist_step_le (z x') (z x) l
  refine (excess_triangle₄ _ (y x' v) _).trans (add_le_add (le_trans ?_ ((excess_le_dist₂ ..).trans a))
    (le_trans ?_ ((excess_comap_le₄ f ..).trans ((excess_le_dist₂ ..).trans b)))) <;> gcongr
  exacts [p.2.le, (Flag.antitone _ (q.2.trans p.1).le).trans (h w), q.1.le]

theorem lawSupportedIn_unitInterval_iff {x : GaussianFoundations.Flag (M.Sub ι)} : x.LawSupportedIn (Icc 0 1) ↔ (∀ t, const 0 t ≤ x t) ∧ ∀ t, x t ≤ const 1 t := by
  simp only [lawSupportedIn_Icc_iff, const_apply]
  refine and_congr ⟨fun h t => ?_, fun h => by simpa using h 0⟩ (forall_congr' fun t => ?_)
  · split_ifs with l; exacts [h ▸ x.antitone l, bot_le]
  · split_ifs with l <;> simp [← not_le, l]

theorem Varies.lawSupportedIn_of_varies [Complete M] {x : GaussianFoundations.Flag (M.Sub ι)} {r} (h : Varies x r) (f : Flag.Map _ (M.Sub Unit)) :
    x.LawSupportedIn (Icc ((x.map f).mean - r) ((x.map f).mean + r)) := by
  have lo {s} (e : x s = ⊤) : s ≤ (x.map f).mean := by
    simpa [mean] using MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const s) (x.map f).integrable ((lawSupportedIn_Ici_iff.2 e).map f)
  have hi {s} (e : x s = ⊥) : (x.map f).mean ≤ s := by
    simpa [mean] using MeasureTheory.integral_mono_ae (x.map f).integrable (MeasureTheory.integrable_const s) (((lawSupportedIn_Iio_iff.2 e).map f).mono Iio_subset_Iic_self)
  refine lawSupportedIn_Icc_iff.2 ⟨top_unique (ge_of_tendsto (x.tendsto_lt _) (eventually_nhdsWithin_of_forall fun s (l : s < _) => ?_)), fun t l => ?_⟩
  · obtain ⟨t, a, b⟩ := exists_between (lt_sub_iff_add_lt.1 l); exact ((h s t a).resolve_right (mt hi b.not_ge)).ge
  · obtain ⟨s, a, b⟩ := exists_between (lt_sub_iff_add_lt.2 l); exact (h s t (by linarith)).resolve_left (mt lo a.not_ge)

structure FiniteIndexedSubspace (Ω : Lin) where
  {ι : Type}
  [finite : Finite ι]
  val : Ω.Sub ι

attribute [instance] FiniteIndexedSubspace.finite

variable [Complete Ω] [Complete M] (j : SitedFieldEmbedding F Ω) (i : SitedFieldEmbedding F M) (G : SubField M)

@[mk_iff] structure Partial (Λ : Set (FiniteIndexedSubspace Ω)) (𝒯 : Set (Set Site)) (x : ∀ a : FiniteIndexedSubspace Ω, GaussianFoundations.Flag (M.Sub a.ι)) : Prop where
  mem : ∀ a ∈ Λ, ∀ t, G (x a t)
  scoresIn : ∀ a ∈ Λ, (x a).LawSupportedIn (Icc 0 1)
  mean : ∀ a ∈ Λ, (x a).mean = rk a.val
  below : ∀ a ∈ Λ, Below j i (ind a.val) (x a)
  le_comap : ∀ a ∈ Λ, ∀ b ∈ Λ, ∀ f, a.val ≤ b.val.comap f → ∀ t, x a t ≤ (x b t).comap f
  passes (α : Type) [Finite α] (Y : α → Ω.Sub Unit) : (∀ k, ⟨Y k⟩ ∈ Λ) → Passes j i Y fun k => x ⟨Y k⟩
  off : ∀ a ∈ Λ, ∀ T ∈ 𝒯, On Tᶜ a.val → ∀ t, On Tᶜ (x a t)

variable {j i G} {Λ Λ' : Set (FiniteIndexedSubspace Ω)} {𝒯 𝒯' : Set (Set Site)} {x y : ∀ a : FiniteIndexedSubspace Ω, GaussianFoundations.Flag (M.Sub a.ι)} {H : SubField Ω}

theorem isClosed_partial : IsClosed {x | Partial j i G Λ 𝒯 x} := by
  have c a : Continuous fun x : ∀ a : FiniteIndexedSubspace Ω, GaussianFoundations.Flag (M.Sub a.ι) => x a := continuous_apply a
  have s a : IsClosed {x : ∀ a : FiniteIndexedSubspace Ω, GaussianFoundations.Flag (M.Sub a.ι) | (x a).LawSupportedIn (Icc 0 1)} := by
    simpa only [lawSupportedIn_unitInterval_iff, comap_one] using
      (isClosed_le_comap (continuous_const (y := const 0)) (c a) (1 : Mat a.ι a.ι)).and (isClosed_le_comap (c a) (continuous_const (y := const 1)) (1 : Mat a.ι a.ι))
  simp only [partial_iff]
  refine .and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))))) <;> iterate 2 rw [ofPred_forall]; refine isClosed_iInter fun _ => ?_
  · exact (isClosed_in (G.closed _)).preimage (c _)
  · exact s _
  · exact isClosed_eq (continuous_mean.comp (c _)) continuous_const
  · simpa only [Below, ofPred_forall] using isClosed_iInter fun Z => isClosed_le continuous_const ((continuous_meanOn_left (i Z)).comp' (c _))
  · iterate 4 rw [ofPred_forall]; refine isClosed_iInter fun _ => ?_
    exact isClosed_le_comap (c _) (c _) _
  · iterate 2 rw [ofPred_forall]; refine isClosed_iInter fun _ => ?_
    exact (isClosed_passes _).preimage (continuous_pi fun _ => c ⟨_⟩)
  · iterate 3 rw [ofPred_forall]; refine isClosed_iInter fun _ => ?_
    exact (isClosed_in (On.closed _ _)).preimage (c _)

namespace Partial
variable (h : Partial j i G Λ 𝒯 x)
include h

theorem mono (l : Λ' ⊆ Λ) (k : 𝒯' ⊆ 𝒯) : Partial j i G Λ' 𝒯' x :=
  ⟨(h.mem · <| l ·), (h.scoresIn · <| l ·), (h.mean · <| l ·), (h.below · <| l ·), fun a m b n => h.le_comap a (l m) b (l n),
    fun α _ Y m => h.passes α Y (l <| m ·), fun a m T n => h.off a (l m) T (k n)⟩

theorem single {Y : Ω.Sub Unit} (m : ⟨Y⟩ ∈ Λ) : Single j i G Y (x ⟨Y⟩) :=
  ⟨h.mem _ m, h.mean _ m, fun s t l => (le_or_gt s 0).imp (IsWeight.eq_top ⟨_, h.scoresIn _ m⟩) fun _ => (lawSupportedIn_Icc_iff.1 (h.scoresIn _ m)).2 t (by linarith),
    h.passes _ _ fun _ => m⟩

theorem base {X : F.Sub ι} (m : ⟨j X⟩ ∈ Λ) : x ⟨j X⟩ = ind (i X) := by
  have s := h.scoresIn _ m
  have l : rk X ≤ (x ⟨j X⟩ ⊓ ind (i X)).mean := le_trans (by simpa using h.below _ m X) <| (integrates_meanOn (x ⟨j X⟩) (i X)).le (integrates_mean _) fun t => by
    rw [Flag.inf_apply, ind_apply]; split_ifs with a b
    exacts [by simp [IsWeight.eq_top ⟨_, s⟩ a], le_rfl, by simp [(lawSupportedIn_Icc_iff.1 s).2 t (not_le.1 b)]]
  exact (eq_of_le_of_mean_le inf_le_left (by simpa [h.mean _ m])).symm.trans (eq_of_le_of_mean_le inf_le_right (by simpa))

protected theorem mid (k : Partial j i G Λ 𝒯 y) : Partial j i G Λ 𝒯 fun a => mid (x a) (y a) where
  mem a m := In.mid (h.mem a m) (k.mem a m) (isLat_class G.toClass) (G.closed _)
  scoresIn a m := (lawSupportedIn_smul (lawSupportedIn_add₃ (h.scoresIn a m) (k.scoresIn a m)) (by simp)).mono (by norm_num)
  mean a m := by simp [h.mean a m, k.mean a m]
  below a m Z := by have := le_pair_mid (ind (i Z)) (x a) (y a); simp only [pair_ind] at this; linarith [h.below a m Z, k.below a m Z]
  le_comap a m b n f l := mid_le_comap (h.le_comap a m b n f l) (k.le_comap a m b n f l)
  passes α _ Y m := (h.passes α Y m).mid (k.passes α Y m)
  off a m T n o := In.mid (h.off a m T n o) (k.off a m T n o) (isLat_class _) (On.closed _ _)

omit h

protected theorem perm (h : Partial j i G {a | H a.val} 𝒯 x) {g : Equiv.Perm Site} (f : ∀ T ∈ 𝒯, ∀ s ∈ T, g s = s) :
    Partial j i G {a | H a.val} 𝒯 fun a => img (perm g) (x ⟨perm g⁻¹ a.val⟩) where
  mem a m t := G.perm_mem g (h.mem ⟨_⟩ (H.perm_mem _ m) t)
  scoresIn a m := (h.scoresIn ⟨_⟩ (H.perm_mem _ m)).map _
  mean a m := ((Map.isEmb_ofEmb _).mean _).trans ((h.mean ⟨_⟩ (H.perm_mem _ m)).trans (Emb.rk_eq ..))
  below a m := by simpa [img] using (h.below ⟨_⟩ (H.perm_mem g⁻¹ m)).perm g
  le_comap a m b n f l t := (perm g).le_comap (h.le_comap ⟨_⟩ (H.perm_mem _ m) ⟨_⟩ (H.perm_mem _ n) f ((perm g⁻¹).le_comap l) t)
  passes α _ Y m := by simpa using (h.passes α (perm g⁻¹ <| Y ·) fun k => H.perm_mem _ (m k)).perm g
  off a m T n o t := Remote.off_perm (h.off ⟨_⟩ (H.perm_mem _ m) T n (Remote.off_perm o (Remote.inv_fix (f T n))) t) (f T n)

end Partial

theorem exists_of_finite (h : ∀ Λ' ⊆ Λ, ∀ 𝒯' ⊆ 𝒯, Λ'.Finite → 𝒯'.Finite → ∃ x, Partial j i G Λ' 𝒯' x) : ∃ x, Partial j i G Λ 𝒯 x := by
  obtain ⟨x, m⟩ := exists_mem_of_hasMid (J := {Λ' // Λ' ⊆ Λ ∧ Λ'.Finite} × {𝒯' // 𝒯' ⊆ 𝒯 ∧ 𝒯'.Finite}) (C := fun p => {x | Partial j i G p.1 p.2 x} ∩ Λᶜ.pi fun _ => {0})
    (fun _ => isClosed_partial.inter (isClosed_set_pi fun _ _ => isClosed_singleton))
    (fun _ x a y b => ⟨a.1.mid b.1, fun c m => by simp [show x c = 0 from a.2 c m, show y c = 0 from b.2 c m]⟩)
    (fun a => ⟨(⟨Λ ∩ {a}, inter_subset_left, toFinite _⟩, ⟨∅, by simp⟩), rk (⊤ : M.Sub a.ι), fun x k => by
      by_cases m : a ∈ Λ
      · rw [norm_sq]
        exact (MeasureTheory.integral_mono_ae (x a).integrable_sq (MeasureTheory.integrable_const 1)
          (Eventually.mono (k.1.scoresIn a ⟨m, rfl⟩) fun _ m => pow_le_one₀ m.1 m.2)).trans (by simp)
      · simp [show x a = 0 from k.2 a m]⟩)
    fun s => by
      classical
      obtain ⟨x, k⟩ := h _ (iUnion₂_subset fun p _ => p.1.2.1) _ (iUnion₂_subset fun p _ => p.2.2.1)
        (s.finite_toSet.biUnion fun p _ => p.1.2.2) (s.finite_toSet.biUnion fun p _ => p.2.2.2)
      refine ⟨Λ.piecewise x 0, fun p m => ⟨?_, fun a m => piecewise_eq_of_notMem _ _ _ m⟩⟩
      have e a (m : a ∈ p.1.1) : Λ.piecewise x 0 a = x a := piecewise_eq_of_mem _ _ _ (p.1.2.1 m)
      simpa +contextual only [mem_ofPred, partial_iff, e] using k.mono (subset_biUnion_of_mem (u := (·.1.1)) m) (subset_biUnion_of_mem (u := (·.2.1)) m)
  have k Λ' (l : Λ' ⊆ Λ) (f : Λ'.Finite) := (m (⟨Λ', l, f⟩, ⟨∅, by simp⟩)).1
  have one a (m : a ∈ Λ) := k {a} (by simpa) (by simp)
  exact ⟨x, fun a m => (one a m).mem a rfl, fun a m => (one a m).scoresIn a rfl, fun a m => (one a m).mean a rfl, fun a m => (one a m).below a rfl,
    fun a m b n => (k {a, b} (pair_subset m n) (by simp)).le_comap a (.inl rfl) b (.inr rfl),
    fun α _ Y m => (k _ (range_subset_iff.2 m) (finite_range _)).passes α Y fun k => ⟨k, rfl⟩,
    fun a _ T _ => (m (⟨{a}, by simpa⟩, ⟨{T}, by simpa⟩)).1.off a rfl T rfl⟩

theorem Partial.insert (h : Partial j i G {a | H a.val} 𝒯 x) (c : (⋃₀ 𝒯).Countable) {T : Set Site} (t : T.Countable) (d : Disjoint T (⋃₀ 𝒯)) :
    ∃ x, Partial j i G {a | H a.val} (insert T 𝒯) x := exists_of_finite fun Λ l 𝒯' k fin _ => by
  have := fin.to_subtype
  choose S sub s o using fun a : {a : Λ // On Tᶜ a.1.val} => On.exists_countable a.2
  choose U _ u ox using fun a : Λ => Shadow.exists_countable fun t => on_univ (x a t)
  obtain ⟨g, f, off⟩ := exists_perm_disjoint (c.union (countable_iUnion s)) (countable_iUnion u) t
    (d.union_right (disjoint_iUnion_right.2 fun a => disjoint_compl_right.mono_right (sub a)))
  have p := (h.perm (g := g) fun T m s n => f s (.inl ⟨T, m, n⟩)).mono l subset_rfl
  refine ⟨_, { p with off := fun a m T' n q => ?_ }⟩
  obtain rfl | n := k n
  · rw [On.fixed (o ⟨⟨a, m⟩, q⟩) (Remote.inv_fix fun s n => f s (.inr (mem_iUnion_of_mem _ n)))]
    exact fun t => On.compl (On.image (On.mono (ox ⟨a, m⟩ t) (subset_iUnion U _)) g) off
  · exact p.off a m _ n q

theorem exists_whole (h : ∀ Λ ⊆ {a : FiniteIndexedSubspace Ω | H a.val}, Λ.Finite → ∃ x, Partial j i G Λ ∅ x) :
    ∃ x, Partial j i G {a | H a.val} ∅ x ∧ ∀ a S, H a.val → On S a.val → ∀ t, On S (x a t) := by
  classical
  suffices ∃ x, Partial j i G {a | H a.val} {T | T.Countable} x from this.imp fun x k => ⟨k.mono subset_rfl (empty_subset _), fun a S m o t => by
    obtain ⟨U, u, q⟩ := exists_on (x a t)
    exact On.mono (On.inter q (k.off a m (U \ S) (u.mono sdiff_subset) (On.compl o disjoint_sdiff_left) t)) (by clear * -; grind)⟩
  refine exists_of_finite fun Λ l 𝒯 c _ fin => ?_
  have := fin.fintype
  let χ s : Finset 𝒯 := {T | s ∈ T.1}
  have count (b : Finset 𝒯) (n : b.Nonempty) : (χ ⁻¹' {b}).Countable := let ⟨T, m⟩ := n; Countable.mono (by rintro s rfl; simpa [χ] using m) (c T.2)
  obtain ⟨x, p⟩ : ∃ x, Partial j i G {a | H a.val} ((χ ⁻¹' {·}) '' {b | b.Nonempty}) x := by
    refine (toFinite _).induction_on_subset (motive := fun B _ => ∃ x, Partial j i G {a | H a.val} ((χ ⁻¹' {·}) '' B) x) _
      (exists_of_finite fun Λ l _ k f _ => (h Λ l f).imp fun _ p => p.mono subset_rfl (by simpa using k)) fun {b B} m l n ⟨x, p⟩ => ?_
    rw [image_insert_eq]
    exact p.insert (sUnion_image .. ▸ B.to_countable.biUnion fun b m => count b (l m)) (count b m) (by clear * - n; simp [disjoint_left]; grind)
  refine ⟨x, { p.mono l subset_rfl with off := fun a m T n o t => ?_ }⟩
  have : On (χ ⁻¹' {b | ⟨T, n⟩ ∈ b})ᶜ (x a t) := by
    refine (toFinite _).induction_on_subset (motive := fun B _ => On (χ ⁻¹' B)ᶜ (x a t)) _ (by simp) fun {b B} k _ _ ih => ?_
    rw [insert_eq, preimage_union, compl_union]
    exact On.inter (p.off a (l m) _ ⟨b, ⟨_, k⟩, rfl⟩ (On.mono o (compl_subset_compl.2 (by rintro s rfl; simpa [χ] using k))) t) ih
  simpa [χ] using this

theorem exists_packed [IsRich K] [IsRich F] (e : SitedFieldEmbedding K F) (base : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), H (j (e X))) (l : Λ ⊆ {a | H a.val}) (fin : Λ.Finite) :
    ∃ Y, H Y ∧ 1 / 2 < rk Y ∧ ∀ {M : Lin} [Tensor M] [Complete M] {i : SitedFieldEmbedding F M} {G : SubField M} {y},
      (∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), G (i (e X))) → Single j i G Y y → ∃ x, Partial j i G Λ ∅ x := by
  classical
  obtain ⟨κ, _, _, T, m, big, ⟨bot⟩, ⟨top⟩, r⟩ : ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (T : Ω.Sub κ), H T ∧ Nat.card κ < 2 * rk T ∧
      Nonempty (Summand (⊥ : Ω.Sub Unit) T) ∧ Nonempty (Summand (⊤ : Ω.Sub Unit) T) ∧ ∀ a ∈ Λ, Nonempty (Summand a.val T) := by
    obtain ⟨I, 𝒰, n, T, m, h⟩ := Summand.exists_family H.toClass
    obtain ⟨k, a, b, c⟩ := ((h (H.bot (ι := Unit))).and ((h (H.top (ι := Unit))).and (fin.eventually_all.2 fun a m => h (l m)))).exists
    exact ⟨_, _, inferInstance, (T k).prod (⊤ : Ω.Sub (Fin (n k + 1))), H.prod (m k) H.top, by simp; linarith [rk_nonneg (T k)],
      a.map (·.trans .inl), b.map (·.trans .inl), fun a m => (c a m).map (·.trans .inl)⟩
  replace r a m := (r a m).some
  obtain ⟨S, s, o⟩ := exists_on T
  obtain ⟨Φ, p, -, q⟩ := (rich_top (Ω := K)).ample.exists_packing κ s
  replace p := p.hom e.toHom; replace q := j.on (e.on q)
  refine ⟨pack (j (e Φ)) T, H.pack (base Φ) m, ?_, fun g h => ?_⟩
  · rw [(p.hom j.toHom).packs.rk_pack (On.indep_compl o (Class.packBase _ q)), (p.hom j.toHom).rk_base, lt_mul_inv_iff₀ (by exact_mod_cast Nat.card_pos)]
    linarith
  obtain ⟨x, mem, mean, var, below, pass⟩ := h.exists_unpacked p (g Φ) (On.indep_compl o q)
  have sc : x.LawSupportedIn (Icc 0 1) := Eventually.mono ((var.lawSupportedIn_of_varies (summand bot)).and (var.lawSupportedIn_of_varies (summand top))) fun t m => by
    simp only [(below.summand mean _).2] at m; exact ⟨by simpa using m.2.1, by simpa using m.1.2⟩
  refine ⟨fun a => if m : a ∈ Λ then x.map (summand (r a m)) else 0, fun a m => ?_, fun a m => ?_, fun a m => ?_, fun a m => ?_, fun a m b n => ?_,
    fun α _ Y m => ?_, by simp⟩ <;> simp only [m, dite_true]
  exacts [fun t => Class.comap _ (mem t), sc.map _, (below.summand mean _).2, (below.summand mean _).1,
    by simp only [n, dite_true]; exact fun _ => below.summand_le mean _ _, pass fun k => r _ (m k)]

end RankTwoForms.Algebraicity₂.DeFinettiTheory
