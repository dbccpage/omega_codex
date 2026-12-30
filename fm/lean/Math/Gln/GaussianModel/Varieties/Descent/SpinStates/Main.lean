import Gln.GaussianModel.Varieties.Descent.SpinStates.StateExistence
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
variable {F R κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {K : Smoother R S} {v : Window R S γ.n} {A : Arm γ K v}
local notation "𝕌" => UltraPower R γ.filter
local notation "𝕍" => UltraPower R γ.sat.filter

structure State.Imitates (T : State A (.ofHom γ.toSat)) (r : ℝ) (X : Submodule 𝕌 𝕌) (h : Sym) (Y Z : κ → Submodule 𝕌 𝕌) : Prop where
  apart : T.home ⫫ h • A.frame
  upper (i k) (φ : Option (Fin K.size) → 𝕌) : (∀ p, φ p ∈ A.ring ∧ φ p ∈ A.head ⊓ Y k) → rdim 𝕍 ↥(⨆ p, 𝕍 ∙ T.α i (φ p)) ≤ r * rdim 𝕌 ↥(X ⊓ A.head ⊓ Y k)
  lower (i k) : r * rdim 𝕌 ↥(X ⊓ A.head ⊓ Y k) ≤
    rdim 𝕍 ↥(((v.var γ.filter).map (T.α i)).deg K.centre ⊓ kernel (T.α i <| A.g ·) ⊓ along (Extension.ofHom γ.toSat).ι.toRingHom (Y k))
  upper₂ {i j} {g : Sym} (k l) (φ ψ : Option (Fin K.size) → 𝕌) : i ≠ j → g • T.home = T.home → g • A.frame = h • A.frame → (∀ p, φ p ∈ A.ring ∧ φ p ∈ A.head ⊓ Y k) →
    (∀ p, ψ p ∈ A.ring ∧ ψ p ∈ A.head ⊓ Y l) →
      rdim 𝕍 ↥(⨆ (q) (p), 𝕍 ∙ (T.α i (φ p) * g • T.α j (ψ q))) ≤ r * rdim 𝕌 ↥(X ⊓ A.head ⊓ Y k) * (r * rdim 𝕌 ↥(X ⊓ A.head ⊓ Y l))
  lower₂ {i j} {g : Sym} (k) : i ≠ j → g • T.home = T.home → g • A.frame = h • A.frame → letI M i := ((v.var γ.filter).map (T.α i)).deg K.centre ⊓ kernel (T.α i <| A.g ·)
    r ^ 2 * rdim 𝕌 ↥(X ⊓ A.head ⊓ h • (X ⊓ A.head) ⊓ Z k) ≤ rdim 𝕍 ↥(M i ⊓ g • M j ⊓ along (Extension.ofHom γ.toSat).ι.toRingHom (Z k))

variable (γ) in
private theorem exists_limit : ∃ Λ : (ℕ → 𝕌) →+* 𝕍, (∀ x, Filter.Tendsto (‖x ·‖) (Filter.hyperfilter ℕ) (nhds ‖Λ x‖)) ∧ (∀ (g : Sym) x, g • Λ x = Λ (g • x)) ∧
    (∀ x, Λ (fun _ => x) = (Extension.ofHom γ.toSat).ι x) ∧ ∀ a, Λ (γ.emb <| a ·) = γ.sat.emb (.mk _ a) := by
  have h := Germs.exists_flatten R (Filter.hyperfilter ℕ) γ.filter
  refine ⟨h.choose.toRingHom.comp (UltraPower.mk _), fun x => (Neumann.norm_map h.choose.toRingHom _).symm ▸ UltraPower.tendsto_rank _ x,
    fun g x => (map_smul h.choose.toOpHom g _).symm.trans (congrArg _ (UltraPower.smul_mk ..)), fun x => ?_, fun a => congrArg h.choose (UltraPower.map_mk γ.emb.toOpHom a).symm⟩
  obtain ⟨x, rfl⟩ := UltraPower.mk_surjective _ x
  exact (h.choose_spec fun _ => x).trans (UltraPower.reindex_mk (h := γ.toSat.tendsto) x).symm

variable [Nonempty S.ι] [RamanujanBound.IsHard (lin F)] {B : Heart.Probes R S.width} {C : ℝ} {a₀ : ℕ} {grid : Finset ℤ} (good : B.Good S K.len C a₀ grid)
include good

theorem IsWild.exact {l W} (w : IsWild γ a₀ l W) (P : Rig B γ.n K.len) (d : Disjoint P.sites (.range l)) (a : ℤ) (lo : 1 ≤ a) (hi : a + S.width < K.high) :
    (P.mid.v.var γ.filter).Exact (P.mid.wild W) a := by
  lift a to ℕ using by omega
  exact w.exact_of_lt P d good a (by unfold Smoother.len; omega)

set_option maxHeartbeats 1600000 in
variable (γ κ) in
theorem exists_state [Saturated F] [γ.HasSections] [Fintype κ] (div : S.Divides a₀) : ∃ P : Rig B γ.n K.len, ∀ (A : Arm γ K P.mid.v) (l : Frame) W (h : Sym) (Y Z : κ → Submodule 𝕌 𝕌),
    IsWild γ a₀ l W → P.mid.wild W ≠ ⊥ → l ⫫ A.frame → Disjoint P.sites (.range l ∪ .range A.frame) →
    Disjoint (P.sites ∪ (.range l ∪ .range A.frame)) (h '' (P.sites ∪ (.range l ∪ .range A.frame))) →
    (∀ k, IsRat γ.emb.toOpHom (Y k) ∧ Lies (zone A.frame {0, 2, 3, 4}) (Y k) ∧ Y k ≤ (A.m.var _).deg K.centre) →
    (∀ k, IsRat γ.emb.toOpHom (Z k) ∧ Lies (zone A.frame {0, 2, 3, 4} ∪ h '' zone A.frame {0, 2, 3, 4}) (Z k) ∧ Z k ≤ (A.m.var _).deg K.centre ⊓ h • (A.m.var _).deg K.centre) →
      ∃ r > 0, ∃ T : State A (.ofHom γ.toSat), T.Imitates r (P.mid.wild W) h Y Z := by
  obtain ⟨r, r0, small⟩ := exists_pos_mul_lt one_pos (Fintype.card (Fin 3 ⊕ Option (Option κ) ⊕ Option (Option κ)) * (K.len + 1) : ℝ)
  obtain ⟨P, src, tgt, mid⟩ := exists_rig S γ div r0 B K.len (good.le_tw 1)
  refine ⟨P, fun A l W h Y Z w ne dl dP dh hY hZ => ?_⟩
  rw [Set.disjoint_union_right] at dP
  have hY' (k : Option κ) : letI Y := k.elim ((A.m.var γ.filter).deg K.centre) Y; IsRat γ.emb.toOpHom Y ∧ Lies (zone A.frame {0, 2, 3, 4}) Y ∧ Y ≤ (A.m.var _).deg K.centre :=
    k.rec ⟨by rw [Option.elim, A.centre_eq]; exact A.m_rat.1, lies_span ((A.m.lies_ops _ (.inr ⟨_, rfl⟩)).mono (A.m_sites ▸ zone_mono)), le_rfl⟩ hY
  let U (k : Option (Option κ)) := k.elim ⊤ fun k => A.head ⊓ k.elim ((A.m.var γ.filter).deg K.centre) Y
  have fin (k) : Module.Finite 𝕌 (U k) := by
    obtain _ | k := k; · exact Module.Finite.top ..
    obtain ⟨_, _, e⟩ := (hY' k).1
    rw [show U (some k) = _ from congrArg (A.head ⊓ ·) e.symm]; infer_instance
  have lU (k) : Lies (P.sites ∪ .range A.frame) (U k) := k.rec lies_top fun k =>
    lies_inf (A.lies_head.mono (Set.union_subset_union_left _ P.window_subset)) ((hY' k).2.1.mono (zone_subset.trans Set.subset_union_right))
  obtain ⟨G, d⟩ := exists_big P (.range A.frame) U ((mul_assoc ..).ge.trans small.le) src tgt mid ((Set.countable_range l).union (Set.countable_range A.frame)) Set.subset_union_right
    (dP.1.union_right dP.2) lU fun θ o rat k => k.rec (by rw [show U none = ⊤ from rfl, inf_top_eq]; exact (rat none).1) fun k =>
      Arm.isRat_head P.mid A (dP.2.mono_left Set.subset_union_right) o (rat · |>.2 _ (by simpa using K.centre_mem)) (hY' k).1 ((hY' k).2.1.mono zone_subset) (hY' k).2.2
  rw [Set.disjoint_union_right] at d
  have cZ := (Set.countable_range A.frame).union (Set.countable_range (h • A.frame))
  obtain ⟨X, uses, owns, dZ⟩ := exists_setting G w good ne (Set.countable_range _) (d.1.union_left (disjoint_frames.1 dl.symm)) cZ
  obtain ⟨b, range⟩ := exists_range_eq (P.countable.union ((Set.countable_range l).union (Set.countable_range A.frame)))
    ((Set.infinite_range_of_injective l.injective).mono fun _ m => .inr (.inl m))
  have sub : .range A.frame ⊆ Set.range b := range ▸ fun _ m => .inr (.inr m)
  have apart {i j} (n : i ≠ j) {a : Frame} (s : .range a ⊆ Set.range b) : X.Γ i • a ⫫ X.Γ j • a :=
    have s := s.trans (range.subset.trans (Set.union_subset (G.inside.subset.trans uses.subset)
      (Set.union_subset (uses.coefs ▸ Set.subset_union_right) (Set.subset_union_right.trans uses.subset))))
    ((a.lies.mono s).image _).apart ((a.lies.mono s).image _) (X.apart n)
  choose! Δ first second using fun i j (n : i ≠ j) => Frame.exists_perm₂ (b.lies.apart (b.lies.image h) (range ▸ dh)) (apart n subset_rfl)
  have kernels k : ∃ e, Z k = pre ⊥ (γ.emb e) ∧ Lies (.range A.frame ∪ h '' .range A.frame) e := by
    obtain ⟨e, eq⟩ := (hZ k).1.exists_kernel
    have s {z} := Set.union_subset_union (zone_subset (l := A.frame) (s := z)) (Set.image_mono (f := h) (zone_subset (l := A.frame) (s := z)))
    obtain ⟨g, fix, o⟩ := exists_moved e (((Set.countable_range _).union ((Set.countable_range _).image _)).mono (@s {0, 2, 3, 4})) (e := piece 1 A.frame)
      (zone_one (l := A.frame) 1 ▸ .union_left zone_disjoint ((range ▸ dh).symm.mono (Set.image_mono (zone_subset.trans sub)) (zone_subset.trans sub)))
    exact ⟨g • e, by rw [← (hZ k).2.1.fixed fix, eq, copy_pre, copy_bot, ← map_smul]; rfl, o.mono (Set.union_subset s fun _ m => .inl (Set.range_comp_subset_range _ A.frame m))⟩
  choose e ker sites using kernels
  have lies {i j} (n : i ≠ j) (k : Option κ) : Lies (X.Γ i '' .range A.frame ∪ X.Γ j '' .range A.frame) (k.elim 0 (Δ i j • e ·)) := k.rec (lying F _).zero_mem fun k =>
    ((sites k).image _).mono <| by
      rintro _ ⟨s, m | ⟨s, m, rfl⟩, rfl⟩
      exacts [.inl ⟨s, m, (agree_on_frame (first i j n) s (sub m)).symm⟩, .inr ⟨s, m, (agree_on_frame ((mul_smul ..).trans (second i j n)) s (sub m)).symm⟩]
  obtain ⟨Λ, norm, smul, const, rational⟩ := exists_limit γ
  obtain ⟨𝒯, count, loc, mem⟩ : ∃ 𝒯 : Set (Finset ℕ × F), 𝒯.Countable ∧ (∀ τ ∈ 𝒯, γ.emb.toOpHom τ.2 ∈ X.locals τ.1) ∧
      ∀ {i j}, i ≠ j → ∀ k k' (m : Option κ), subTest G X i j k k' ∈ 𝒯 ∧ quotTest G X i j k k' (m.elim 0 (Δ i j • e ·)) ∈ 𝒯 := by
    refine ⟨⋃ (i) (j) (_ : i ≠ j) (k) (k') (m : Option κ), {subTest G X i j k k', quotTest G X i j k k' (m.elim 0 (Δ i j • e ·))}, by simp, ?_, fun {i j} n k k' m => ?_⟩ <;>
      simp only [Set.mem_iUnion]
    · rintro _ ⟨i, j, n, k, k', m, rfl | rfl⟩
      exacts [subTest_eq (X := X) k k' ▸ uses.pair_mem (G.sub_mem k) (G.sub_mem k'), uses.quotTest_mem n d.2 (lies n m) k k']
    · exact ⟨⟨i, j, n, k, k', m, .inl rfl⟩, i, j, n, k, k', m, .inr rfl⟩
  obtain ⟨T⟩ := X.nonempty_spins count loc owns cZ dZ Nat.hyperfilter_le_atTop norm smul
  have le := G.ring_le d.2
  have upper {i j} (n : i ≠ j) k k' := uses.upper T n (lU · |>.mono (Set.union_subset_union_left _ G.subset)) (mem n k k' none).1
  have lower {i j} (n : i ≠ j) k k' m := uses.lower T n d.2 (lies n m) (mem n k k' m).2
  have pos : 0 < rdim 𝕌 (P.mid.wild W) := uses.realDim_img_eq_wild ▸ uses.p_two ▸ X.pos
  have one {i z k} (im : ∀ x ∈ G.ring, ∀ y ∈ G.ring, x ∈ U k → y ∈ U none → T.spin i x * T.spin (i + 1) y ∈ 𝕍 ∙ z) x (a : x ∈ A.ring) (b : x ∈ U k) : T.spin i x ∈ 𝕍 ∙ z := by
    simpa only [(uses.hom T _).1, mul_one] using im x (le a) 1 (one_mem _) b trivial
  obtain ⟨M, home, eq⟩ := uses.exists_state T d.2 good _ const Set.subset_union_left fun i =>
    let ⟨a, _, im, ker⟩ := upper (i.ne_add_one) (some none) none; ⟨.mk _ a, by rw [← rational]; exact ⟨one im, fun g m => ker g (le m)⟩⟩
  have off : A.frame ⫫ T.home ∧ h • A.frame ⫫ T.home := (Set.disjoint_union_left.1 (T.off.symm.mono_left Set.subset_union_left)).imp disjoint_frames.2 disjoint_frames.2
  have two {i j} (n : i ≠ j) : ∃ π : Sym, π • X.Γ i • A.frame = A.frame ∧ π • X.Γ j • A.frame = h • A.frame ∧ ∀ x ∈ A.ring, M.α i x = π • T.spin i x ∧
      ∀ {g : Sym}, g • M.home = M.home → g • A.frame = h • A.frame → g • M.α j x = π • T.spin j x := by
    have ap := (A.frame.lies.mono sub).apart ((A.frame.lies.mono sub).image h) (range ▸ dh)
    obtain ⟨π, fix, e⟩ := Frame.exists_perm (a := (bif · then X.Γ i • A.frame else X.Γ j • A.frame)) (b := (bif · then A.frame else h • A.frame)) (x := T.home)
      (by simp [Pairwise, apart n sub, apart n.symm sub]) (by simp [Pairwise, ap, ap.symm]) (Bool.rec (uses.apart T d.2 j) (uses.apart T d.2 i)) (Bool.rec off.2 off.1)
    exact ⟨π, e true, e false, fun x m => ⟨(one_smul Sym _).symm.trans (eq (one_smul ..) fix (e true) x m), fun a b => eq (home ▸ a) fix ((e false).trans b.symm) x m⟩⟩
  have dim (π : Sym) (z : 𝕍) : rdim 𝕍 ↥(π • (𝕍 ∙ z)) = ‖z‖ := (rdim_smul_eq ..).trans (realDim_span_singleton z)
  have smul_mem {π : Sym} {x : 𝕍} {H : Submodule 𝕍 𝕍} (m : x ∈ H) : π • x ∈ π • H := by rwa [mem_copy, inv_smul_smul]
  have norm_le {π : Sym} {x : 𝕍} {H : Submodule 𝕍 𝕍} (m : π • x ∈ H) : ‖x‖ ≤ rdim 𝕍 H := by simpa using norm_le_realDim H.subtype ⟨_, m⟩
  have lW k : Lies (.range b) (P.mid.wild W ⊓ U k) := by
    have := w.countable.to_subtype
    have t j := (P.mid.lies_total (𝒰 := γ.filter)).apply j |>.mono (show _ ⊆ Set.range b from range ▸ fun _ m => .inl (.inr m))
    rw [w.wild_eq P dP.1]
    exact lies_inf (lies_inf (t _) (lies_iInf fun c => lies_pre (by cases w.mark c; exacts [lies_bot, t _]) ((w.lies_coef c).mono (range ▸ fun _ m => .inr (.inl m)))))
      ((lU k).mono (range ▸ Set.union_subset_union_right _ Set.subset_union_right))
  have all : P.mid.wild W ⊓ U none = P.mid.wild W := inf_top_eq _
  refine ⟨_, inv_pos.2 pos, M, home ▸ off.2.symm, fun i k φ m => ?_, fun i k => ?_, fun {i j g} k k' φ ψ n a b m m' => ?_, fun {i j g} k n a c => ?_⟩
  · obtain ⟨π, -, -, e⟩ := two i.ne_add_one
    obtain ⟨z, small, im, -⟩ := upper i.ne_add_one (some k) none
    refine (dim_mono (iSup_le fun p => (Submodule.span_singleton_le_iff_mem ..).2 ((e _ (m p).1).1 ▸ smul_mem (one im _ (m p).1 (m p).2)))).trans ((dim ..).trans_le (small.trans_eq ?_))
    rw [all, sq, mul_div_mul_right _ _ pos.ne', inf_assoc (P.mid.wild W)]; exact div_eq_inv_mul ..
  · obtain ⟨π, -, -, e⟩ := two i.ne_add_one
    obtain ⟨z, big, -, kill⟩ := lower i.ne_add_one (some k) none none
    replace kill g (m : g ∈ A.ring) (k : ∀ x ∈ A.head ⊓ Y k, x * g = 0) : π • z * M.α i g = 0 := by rw [(e g m).1, ← smul_mul', (kill g (le m)).1 k, smul_zero]
    refine le_of_eq_of_le ?_ (big.trans (norm_le ⟨A.mem_main (M.hom i) (hY k).2.2 kill,
      have : Module.Finite 𝕌 (Y k) := let ⟨_, _, e⟩ := (hY k).1; e ▸ inferInstance
      A.mem_along (M.spect i) (hY k).2.1 kill⟩))
    rw [inf_of_le_left (b := pre ⊥ _) fun _ _ => by simp, rdim_inf_eq_mul_of_indep (((lW _).image _).apart ((lW _).image _)
      (by simpa only [Frame.image_range] using disjoint_frames.1 (apart i.ne_add_one subset_rfl))), rdim_smul_eq, rdim_smul_eq, all, sq, mul_div_mul_right _ _ pos.ne', inf_assoc (P.mid.wild W)]
    exact inv_mul_eq_div ..
  · obtain ⟨π, -, -, e⟩ := two n
    obtain ⟨z, small, im, -⟩ := upper n (some k) (some k')
    refine (dim_mono (iSup₂_le fun q p => (Submodule.span_singleton_le_iff_mem ..).2 ?_)).trans ((dim π _).trans_le (small.trans_eq ?_))
    · rw [(e _ (m p).1).1, (e _ (m' q).1).2 a b, ← smul_mul']; exact smul_mem (im _ (le (m p).1) _ (le (m' q).1) (m p).2 (m' q).2)
    · rw [inf_assoc (P.mid.wild W), inf_assoc (P.mid.wild W), sq, mul_div_mul_comm, div_eq_inv_mul, div_eq_inv_mul]; rfl
  obtain ⟨π, ei, ej, eq⟩ := two n
  obtain ⟨z, big, zero, kill⟩ := lower n (some none) (some none) k
  refine le_of_eq_of_le ?_ (big.trans (norm_le (π := π) ⟨⟨A.mem_main (M.hom i) le_rfl fun g m k => by rw [(eq g m).1, ← smul_mul', (kill g (le m)).1 k, smul_zero],
    mem_copy.2 (A.mem_main (M.hom j) le_rfl fun x m k => (smul_eq_zero_iff_eq g).1 (by rw [smul_mul', smul_inv_smul, (eq x m).2 a c, ← smul_mul', (kill x (le m)).2 k, smul_zero]))⟩, ?_⟩))
  · rw [← smul_eq_of_agree (lW _) (agree_on_frame (first i j n)), ← smul_eq_of_agree (lW _) (agree_on_frame ((mul_smul ..).trans (second i j n))), mul_smul,
      show pre ⊥ (γ.emb ((some k).elim 0 (Δ i j • e ·))) = Δ i j • Z k by rw [ker]; simp, ← copy_inf, ← copy_inf, rdim_smul_eq, inv_pow, inv_mul_eq_div]
    refine congrArg (fun H : Submodule 𝕌 𝕌 => rdim 𝕌 H / _) (Submodule.ext fun x => and_congr_left fun m => ?_)
    replace m := (hZ k).2.2 m
    exact ⟨fun k => ⟨⟨k.1.1, k.1.2, m.1⟩, mem_copy.2 ⟨(mem_copy.1 k.2).1, (mem_copy.1 k.2).2, mem_copy.1 m.2⟩⟩,
      fun k => ⟨⟨k.1.1, k.1.2.1⟩, mem_copy.2 ⟨(mem_copy.1 k.2).1, (mem_copy.1 k.2).2.1⟩⟩⟩
  have fix : (π * Δ i j) • e k = e k := (sites k).fixed <| by
    rintro s (m | ⟨s, m, rfl⟩)
    exacts [(congrArg π (agree_on_frame (first i j n) s (sub m))).trans (fixes_frame ((mul_smul ..).trans ei) s m),
      (congrArg π (agree_on_frame ((mul_smul ..).trans (second i j n)) s (sub m))).trans (agree_on_frame ((mul_smul ..).trans ej) s m)]
  rw [ker, along_pre, along_bot, ← fix, mul_smul]
  simpa [const] using congr(π • $zero)
end GaussianVarieties.Descent
