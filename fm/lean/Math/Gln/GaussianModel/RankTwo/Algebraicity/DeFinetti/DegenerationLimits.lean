import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.FieldDegeneration

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Set Filter Topology

variable {I : Type} {𝒰 : Ultrafilter I} {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete Ω] {M : I → Lin} [∀ n, Tensor (M n)] [∀ n, Complete (M n)]
  {G : ∀ n, SubField (M n)} {j : SitedFieldEmbedding F Ω} {P : Spins} {S : Set Site}

theorem exists_limit {x : ∀ n, RankOneConstantFlag (M n)} {s : ℝ} (o : ∀ᶠ n in 𝒰, ∀ t, On (P.sites {0}) (x n t) ∧ G n (x n t)) (v : ∀ r > 1, ∀ᶠ n in 𝒰, Varies (x n) r)
    (m : Tendsto (fun n => (x n).mean) 𝒰 (𝓝 s)) : ∃ y : RankOneConstantFlag (FieldUltraproduct 𝒰 M), ∀ {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding F Ω} {i Y},
      On (P.sites {0}) Y → rk Y = s → (∀ d Z, ∃ Z' f, HasLim Z' ∧ ulim 𝒰 Z' = i Z ∧ Tendsto f 𝒰 (𝓝 ((copySum P (ind Y) d).meanOn (j Z))) ∧
        ∀ᶠ n in 𝒰, f n ≤ (copySum P (x n) d).meanOn (Z' n)) → Single j i (.uprod 𝒰 G) Y y := by
  classical
  let p n (z : RankOneConstantFlag (M n)) := (∀ t, On (P.sites {0}) (z t)) ∧ z.LawSupportedIn (Icc (s - 3) (s + 3))
  obtain ⟨z, k, e⟩ : ∃ z : ∀ n, RankOneConstantFlag (M n), (∀ n, p n (z n)) ∧ ∀ᶠ n in 𝒰, z n = x n := by
    refine ⟨fun n => if p n (x n) then x n else const s, fun n => ?_, ?_⟩
    · dsimp only; split_ifs with k; exacts [k, ⟨(isLat_class _).const _, lawSupportedIn_Icc_iff.2 (by simp only [const_apply]; clear * -; grind)⟩]
    filter_upwards [o, v 2 one_lt_two, m (Icc_mem_nhds (sub_one_lt s) (lt_add_one s))] with n o v m
    exact ite_eq_left ⟨(o · |>.1), (v.lawSupportedIn_of_varies .id).mono (Icc_subset_Icc (by simp; linarith [m.1]) (by simp; linarith [m.2]))⟩
  obtain ⟨y, l⟩ := (FieldUltraproduct.ultra 𝒰 M).exists_flagLim (P.countable_sites _) (k · |>.1) (k · |>.2)
  have (t : ℝ) : HasLim (z · t) := ⟨l.mem t⟩
  have sum d : (FieldUltraproduct.ultra 𝒰 M).FlagLim (fun n => copySum P (z n) d) (copySum P y d) := by
    induction d with
    | zero => exact SitedUltraproduct.flagLim_const _ 0
    | succ d ih => exact ih.add (l.perm _)
  refine ⟨y, fun {_ _ _ _ _ j i Y} oY r h =>
    ⟨l.isIn ((SubField.uprod 𝒰 G).closed _) fun t => SubField.uprod_ultralimit ((o.and e).mono fun n k => k.2 ▸ (k.1 t).2),
    r ▸ tendsto_nhds_unique (l.mean.congr' (e.mono fun _ => congrArg _)) m, fun s t lt => ?_,
    .intro (fun _ => oY) (fun _ => l.on (.of_forall (k · |>.1))) fun d => Below.comap (y := copySum P (ind Y) d) (x := copySum P y d) (fun Z => ?_)
      (.pull ((), ·)) (fun _ => by ext; simp [Unique.forall_iff]) fun _ => by ext; simp [Unique.forall_iff]⟩⟩
  · obtain ⟨t', a, b⟩ := exists_between lt
    obtain ⟨s', a, c⟩ := exists_between (lt_sub_iff_add_lt.2 a)
    obtain ⟨r, r1, c⟩ := exists_between (lt_sub_comm.1 c)
    refine (Ultrafilter.eventually_or.1 (((v r r1).and e).mono fun n k => (k.2 ▸ k.1 : Varies (z n) r) s' t' (by linarith))).imp (fun k => ?_) fun k => ?_
    exacts [top_unique (((ultralimit_congr₄ k).trans ultralimit_top₂).ge.trans (l.near a).2), bot_unique ((l.near b).1.trans ((ultralimit_congr₄ k).trans ultralimit_bot).le)]
  obtain ⟨Z', f, lim, q, t, le⟩ := h d Z
  exact q ▸ le_of_tendsto_of_tendsto t ((sum d).meanOn lim.out) ((le.and e).mono fun n k => by simpa only [k.2] using k.1)

variable (j) in
theorem exists_room (s : S.Countable) : ∃ P : Spins, S ⊆ P.sites {0} ∧ ∀ {M : Lin} [Tensor M] [Complete M] {i : SitedFieldEmbedding F M} {G Y}, On S Y →
    (∃ x, Single j i G Y x) → ∃ x, Single j i G Y x ∧ ∀ t, On (P.sites {0}) (x t) := by
  obtain ⟨R, r, n⟩ := exists_infinite_sites
  obtain ⟨k, d⟩ := Site.exists_disjoint r s
  obtain ⟨P, e, -⟩ := exists_spins (s.union (r.image k)) countable_empty
  refine ⟨P, e ▸ subset_union_left, fun {M _ _ i G Y} o ⟨x, h⟩ => ?_⟩
  obtain ⟨T, t, q⟩ := exists_sites ![x]
  obtain ⟨g, f, l⟩ := Remote.exists_perm_into s (t.mono sdiff_subset) (n.image k.injective.injOn) disjoint_sdiff_right d
  refine ⟨img (perm g) x, ⟨fun t => G.perm_mem g (h.mem t), ((Map.isEmb_ofEmb _).mean _).trans h.mean, fun s t l => ?_, ?_⟩,
    fun t => On.mono (On.image (q 0 t) g) (by rw [e]; clear * - f l; grind)⟩
  · obtain k | k := h.varies s t l <;> simp [k]
  · simpa only [On.fixed o f] using h.passes.perm g

theorem Single.ulim {i : ∀ n, SitedFieldEmbedding F (M n)} {Y} (h : ∀ᶠ n in 𝒰, ∃ x, Single j (i n) (G n) Y x) : ∃ x, Single j (.ulim 𝒰 i) (.uprod 𝒰 G) Y x := by
  obtain ⟨S, s, o⟩ := exists_on Y
  obtain ⟨P, l, room⟩ := exists_room j s
  choose! x k using fun n => room (i := i n) (G := G n) o
  replace h := h.mono k; replace o := On.mono o l
  obtain ⟨y, k⟩ := exists_limit (G := G) (h.mono fun _ k t => ⟨k.2 t, k.1.mem t⟩) (fun r l => h.mono fun _ k s t _ => k.1.varies s t (by linarith))
    (tendsto_nhds_of_eventually_eq (h.mono fun _ k => k.1.mean))
  exact ⟨y, k o rfl fun d Z => ⟨(i · Z), _, inferInstance, rfl, tendsto_const_nhds, h.mono fun _ k => k.1.below o k.2 d Z⟩⟩

theorem Single.upow {M : Lin} [Tensor M] [Complete M] {i : SitedFieldEmbedding F M} {G} {H : SubField Ω} (h : ∀ Y, H Y → ∃ x, Single j i G Y x) {Y} :
    H.upow 𝒰 Y → ∃ x, Single (j.upow 𝒰) (i.upow 𝒰) (G.upow 𝒰) Y x := by
  rintro ⟨Y, lim, m, rfl⟩
  obtain ⟨S, s, o⟩ := HasLim.exists_on Y
  obtain ⟨P, l, room⟩ := exists_room j s
  choose x h q using fun n => room (o n) (h _ (m n))
  replace o n := On.mono (o n) l
  obtain ⟨y, k⟩ := exists_limit (G := fun _ => G) (.of_forall fun n t => ⟨q n t, (h n).mem t⟩) (fun r l => .of_forall fun n s t _ => (h n).varies s t (by linarith))
    ((tendsto_rk_ultralimit 𝒰 Y).congr fun n => (h n).mean.symm)
  refine ⟨y, k (on_ultralimit (.of_forall o)) rfl fun d Z => ?_⟩
  obtain ⟨Z, _, rfl⟩ := exists_ultralimit_eq Z
  refine ⟨fun n => i (Z n), _, inferInstance, by simp, ?_, .of_forall fun n => (h n).below (o n) (q n) d (Z n)⟩
  rw [SitedFieldEmbedding.uprod_ultralimit]
  refine SitedUltraproduct.FlagLim.meanOn ?_ HasLim.out
  induction d with
  | zero => exact SitedUltraproduct.flagLim_const _ 0
  | succ d ih => exact ih.add ((SitedUltraproduct.flagLim_ind _ lim.out).perm _)

end RankTwoForms.Algebraicity₂.DeFinettiTheory
