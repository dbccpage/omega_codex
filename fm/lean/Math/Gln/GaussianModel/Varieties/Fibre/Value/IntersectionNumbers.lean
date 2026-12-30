import Gln.GaussianModel.Varieties.Fibre.Value.FlatIdealProduct

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset Contract GaussianCohomology GaussianFoundations.Laurent ClassSpace
open Jets (rlen)
open Fintype (card)

variable {A Λ k : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Ring Λ] [BigLength Λ] {G : Local A} {S : Blocks} {L : Layout S G}
  {X : Variety A} [e : Embedded X S] [base : Jets.Base X] {Q : G.Value Λ} {a b : ℕ} {E : Ord X}

theorem bounded_of_models {M : G.I → X.Mod} (h : ∀ i, E.Models a (L.u i) (M i)) (b : ℕ) :
    ∃ F : ∀ i, Submodule A (Word X (L.u i) E.word → X.A), (∀ i, E.deg (L.u i) (b + a : ℕ) = F i) ∧ Bounded (L.frame.mul (L.power E.word)).w F := by
  choose ν h using h
  obtain ⟨C, l⟩ := exists_finrank_le E (b + a)
  let F (i) : Submodule A (Word X (L.u i) E.word → X.A) := ((M i).deg (b • e.unit (L.u i))).map ((ν i).hom.restrictScalars A)
  have eq (i) : E.deg (L.u i) (b + a : ℕ) = F i := (h i).image b
  refine ⟨F, eq, C, fun i => ?_⟩
  obtain ⟨_, _, -, π, p⟩ := Summand.pi fun _ : Word X (L.u i) E.word => (bounded_forms L X (b + a : ℕ)).choose_spec i
  have le : F i ≤ .pi .univ fun _ => forms L X (b + a : ℕ) i := fun f m w _ => by rw [forms_nat]; simpa only [natCast_zsmul] using! ((eq i).ge m).2 w
  obtain ⟨g, back⟩ := exists_retraction (Submodule.inclusion_injective le) fun r n f m => by
    have d (w) : f.1 w ∈ X.deg ((b + a) • e.unit (L.u i)) := (congr_fun (forms_nat L X _) i).le (f.2 w trivial)
    rw [Submodule.range_inclusion] at m ⊢
    exact (eq i).le ⟨(h i).sat b d n ((eq i).ge m).1, by simpa only [natCast_zsmul] using! d⟩
  have := Module.Finite.of_injective _ (Submodule.inclusion_injective le)
  have := base.flat
  refine ⟨‹_›, inferInstance, ?_, (F i).subtype ∘ₗ g ∘ₗ p.codRestrict, fun _ => (g _).2, fun f m => congr(($((congrArg g (p.codRestrict_apply_cod ⟨f, le m⟩)).trans (back ⟨f, m⟩))).1)⟩
  rw [← (F i).span_eq, ← eq]
  exact (l _ (L.pos i)).trans_eq (congrArg _ (card_power L (0 :: E.word) i).symm)

variable [Field k] [Algebra A k] [RingHomSurjective (algebraMap A k)] {Y : Variety k} [e' : Embedded Y S] [Y.IsSmooth] {p : A} (H : IsResidue k p)
include H

theorem Summand.finrank_map {P V : Type} [AddCommGroup P] [Module A P] [AddCommGroup V] [Module k V] {W : Submodule A P} {x} (h : Summand W x) (r : P →ₛₗ[algebraMap A k] V)
    (ker : ∀ x, r x = 0 → ∃ y, p • y = x) : finrank k (W.map r) = finrank A W := by
  obtain ⟨_, _, -, π, proj⟩ := h
  let B := finBasis A W
  have : LinearIndependent k (r ∘ W.subtype ∘ B) := Fintype.linearIndependent_iff.2 fun c z j => by
    obtain ⟨c, rfl⟩ := H.onto.comp_left c
    obtain ⟨y, z⟩ := ker (∑ j, c j • B j) (by simpa using z)
    exact (H.zero _).2 ⟨B.repr (proj.codRestrict y) j, by simpa [Finsupp.single_apply] using congr(B.repr (proj.codRestrict $z.symm) j)⟩
  rw [← Fintype.card_fin (finrank A W), ← finrank_span_eq_card this, Set.range_comp, Set.range_comp, Submodule.span_image, Submodule.span_image, B.span_eq, W.map_subtype_top]

variable (X Y) in
theorem reducePi_eq_zero {ι : Type} (f) (z : reducePi X Y ι f = 0) : ∃ g, p • g = f := (Classical.skolem.1 fun i => (H.reduces X e').zero.1 congr($z i)).imp fun _ => funext

local notation "ρ" => Embedded.change e e'

variable (Y) in
theorem finrank_sub (J : Ideal X.A) [X.Homog J] (v) (sat : ∀ f ∈ X.deg (e.unit v), p • f ∈ J → f ∈ J) :
    finrank k ↥(Y.deg (e'.unit v) ⊓ (J.map (ρ).ring).restrictScalars k) = finrank A ((X.O.sub J).deg (e.unit v)) := by
  have := base.flat
  have : IsTorsionFree A (X.O.sub J) := inferInstanceAs (IsTorsionFree A (J.restrictScalars A))
  have := (X.O.sub J).finite_deg (e.unit v)
  let r : (X.O.sub J).deg (e.unit v) →ₛₗ[algebraMap A k] Y.A := (reduce X Y).comp (J.subtype.restrictScalars A ∘ₗ Submodule.subtype _)
  rw [← finrank_top A, ← Summand.finrank_map H (W := (⊤ : Submodule A ((X.O.sub J).deg (e.unit v)))) ⟨inferInstance, inferInstance, le_rfl, .id, fun _ => Submodule.mem_top, fun _ _ => rfl⟩ r fun f z =>
    have ⟨g, m, z⟩ := Mod.exists_preimage (p • CategoryTheory.CategoryStruct.id X.O) (n := f.1.1) f.2 ((H.reduces X e').zero.1 z)
    ⟨⟨⟨g, sat g m (Set.mem_of_eq_of_mem z f.1.2)⟩, m⟩, Subtype.ext (Subtype.ext z)⟩]
  refine (LinearEquiv.ofEq _ _ <| le_antisymm (fun f m => ?_) ((Submodule.map_le_iff_le_comap (f := r)).2 fun f _ => Submodule.mem_inf.2 ⟨by exact e.change_unit e' v ▸ (ρ).map_mem (a := f.1.1) f.2, by exact Ideal.mem_map_of_mem (ρ).ring f.1.2⟩)).finrank_eq
  obtain ⟨g, h, z⟩ := (Ideal.mem_map_iff_of_surjective _ (H.reduces X e').surj).1 m.2
  obtain ⟨g, h, z⟩ := H.lift (M := X.O.sub J) (N := Y.O) ((ρ).ring.toSemilinearMap.comp J.subtype) (fun _ _ => (ρ).map_mem) (g := e.unit v) (by simpa using m.1) ⟨⟨g, h⟩, z⟩
  exact ⟨⟨g, h⟩, trivial, z⟩

variable (K : Type) [OpField K] [Algebra k K] {J : G.I → Ideal X.A} [∀ i, X.Homog (J i)] {x : ℝ} {M : G.I → X.Mod} (one : moduleLength Λ Q = 1) (T : Tight L Q J Y p (b + a) x)
  (good : ∀ c, ∀ᶠ i in G.filter, e'.GoodFrom Y.O (b • e'.unit (L.u i) - e'.unit c) ∧ e'.GoodFrom (Y.O.sub ((J i).map (e.change e').ring)) (b • e'.unit (L.u i) - e'.unit c))
include one T good

set_option maxHeartbeats 800000 in
theorem tendsto_meet (ripe : ∀ i, Ripens Y (L.u i) a 0 E (M i)) {f : ℝ} (lim : Tendsto (fun i => finrank A (Submodule.span A (E.deg (L.u i) (b + a : ℕ))) /
    S.vol (L.u i ·) ^ (E.word.length + 1)) G.filter (𝓝 f)) : Tendsto (fun i => twist (b • e'.unit (L.u i)) (ord K ((ρ).pull (M i))) ⬝ ord K (Y.O.quot ((J i).map (ρ).ring)) /
      S.vol (L.u i ·) ^ (E.word.length + 1)) G.filter (𝓝 (f - L.meet X Q (times L Q J (b + a : ℕ)) (b + a) E)) := by
  classical
  obtain ⟨F, eq, B⟩ := bounded_of_models (fun i => (ripe i).imp fun _ => And.left) b
  let θ := action Q (L.frame.mul (L.power E.word))
  let ι (i) : Type := Word X (L.u i) E.word
  let W (i) := Submodule.pi .univ fun _ : ι i => part L J (b + a : ℕ) i
  let r (i) := reducePi X Y (ι i)
  have vol (i) : (card ((L.frame.mul (L.power E.word)).w i) : ℝ) = _ := card_power L (0 :: E.word) i
  have pos (w i) : 0 < card ((L.power w).w i) := Nat.cast_pos.1 ((pow_pos (vol_pos (L.pos i)) _).trans_eq (card_power L w i).symm)
  have pos' := pos (0 :: E.word)
  obtain ⟨C, -, size⟩ := exists_card_word X E.word
  replace size (i) := (size _ (L.pos i)).trans_eq (congrArg _ (card_power L E.word i).symm)
  obtain ⟨D, top⟩ : Bounded (L.frame.mul (L.power E.word)).w fun i => .pi .univ fun _ : ι i => forms L X (b + a : ℕ) i := have ⟨D, h⟩ := bounded_forms L X (b + a : ℕ)
    ⟨C * D, fun i => (Summand.pi fun _ => h i).mono <| by
      rw [sum_const, nsmul_eq_mul, card_univ]
      exact (mul_le_mul_of_nonneg_right (size i) ((Nat.cast_nonneg _).trans (h i).le)).trans_eq (by rw [vol, card_power, L.card, List.length_cons]; ring)⟩
  have lF (i) : F i ≤ .pi .univ fun _ => forms L X (b + a : ℕ) i := fun f m w _ => by rw [forms_nat]; simpa only [natCast_zsmul] using! ((eq i).ge m).2 w
  have lW (i) : W i ≤ .pi .univ fun _ => forms L X (b + a : ℕ) i := Submodule.pi_mono fun _ _ => inf_le_left
  have := θ.finLen pos' one ⟨D, top⟩ lF; have := θ.finLen pos' one ⟨D, top⟩ lW
  have meet : L.meet X Q (times L Q J (b + a : ℕ)) (b + a) E = rlen Λ ↥(θ.span F ⊓ θ.span W) := by
    obtain ⟨c⟩ := exists_coords (A := A) (P := (ι · → A)) (E := fun _ => ⊤) (fun _ k => Pi.single k 1) (fun _ k => .proj k) (by simp) (fun _ p _ => (pi_eq_sum_univ' p).symm) size
    have iff {s : Unit → _} (m : s () ∈ θ.span F) := sliced_iff (J := J) (L.power E.word) c (θ.span_mono lF m)
    exact (meet_eq L X Q (N := .pi .univ fun _ : Unit => (action Q L.frame).span (part L J (b + a : ℕ))) (fun s m a => Action.span_mono _ (fun _ => inf_le_left) (m a trivial)) eq (B.choose_spec · |>.split)).trans <| congrArg _ <| moduleLength_congr
      ⟨⟨⟨fun s => ⟨s.1 (), s.2.1 () trivial, (iff (s.2.1 () trivial)).1 s.2.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
        fun s => ⟨fun _ => s.1, fun _ _ => s.2.1, (iff (s := fun _ => s.1) s.2.1).2 s.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y, ly⟩ := (action Q (L.power E.word)).exists_ratio (pos _) size
  have copies {K z} (h : (action Q L.frame).Ratio (finrank k <| reduced (X := X) L K Y (b + a) ·) z) :
      θ.Ratio (fun i => finrank k (Submodule.pi .univ fun _ : ι i => reduced L K Y (b + a) i)) (y * z) := (ly.mul h).congr fun i => by
    dsimp only
    rw [Fibre.finrank_pi, vol, card_power, L.card]; simp [ι]; ring
  obtain ⟨n, ln⟩ := θ.exists_ratio pos' fun i => ((top i).map (inf_le_of_left_le (b := W i) (lF i)) (r i)).2
  replace lim : θ.Ratio (finrank A <| F ·) f := lim.congr fun i => by rw [eq, Submodule.span_eq, vol]; rfl
  have dim (i) := (B.choose_spec i).finrank_map H (r i) (reducePi_eq_zero X Y H)
  obtain ⟨c, stage⟩ := exists_stage X Y H K
  have cone (g : Y.G) : g - (g - e'.unit c) - e'.unit c ∈ e'.cone := by simp
  have st : ∀ᶠ i in G.filter, (F i ⊓ W i).map (r i) = (F i).map (r i) ⊓ (W i).map (r i) ∧ finrank k ((F i ⊓ W i).map (r i)) =
      chi (twist (b • e'.unit (L.u i)) (ord K ((ρ).pull (M i)) * ord K (Y.O.sub ((J i).map (ρ).ring)))) := (good c).mono fun i h => by
    rw [show W i = .pi .univ fun _ => X.deg ((b + a) • e.unit (L.u i)) ⊓ (J i).restrictScalars A by simp only [W, part]; rw [forms_nat]]
    exact stage (J i) (ripe i) h.2 (cone _) _ (eq i)
  obtain ⟨_, -, kill, -⟩ := T.near _ (lt_add_one x)
  have low := fun {E x} le => θ.le_rlen_span_of_ratio_map (E := E) (x := x) pos' one ⟨D, top⟩ le H.zero r (kills_frame kill _)
  obtain rfl : rlen Λ ↥(θ.span F ⊓ θ.span W) = n := by
    refine le_antisymm ?_ ((low (inf_le_of_left_le <| lF ·) ln).trans (realLength_mono (le_inf (θ.span_mono fun _ => inf_le_left) (θ.span_mono fun _ => inf_le_right))))
    have sup := low (fun i => sup_le (lF i) (lW i)) <| ((lim.add (copies T.ratio)).sub ln).congr' <| st.mono fun i h => by
      have := ((top i).map (lF i) (r i)).1; have := ((top i).map (lW i) (r i)).1
      have := Submodule.finrank_sup_add_finrank_inf_eq ((F i).map (r i)) ((W i).map (r i))
      rw [← h.1, ← Submodule.map_sup, dim, map_pi, map_part H] at this
      dsimp only
      rw [← add_div, ← Nat.cast_add, ← this]; push_cast; ring
    have up : rlen Λ (θ.span W) ≤ y * x := ge_of_tendsto (x := 𝓝[>] x) ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul y) <| eventually_nhdsWithin_of_forall fun t l => by
      obtain ⟨_, K, kill, ⟨z, l, lim⟩, near⟩ := T.near t l
      exact (θ.rlen_span_le_of_ratio pos' one ⟨D, top⟩ lW H.zero r (kills_frame kill _) (fun _ => reducePi_eq_zero X Y H) _ (copies lim)
        (near.mono fun i h f m j l z w t => h _ (m w t) j l (z w t).2)).trans (mul_le_mul_of_nonneg_left l (ge_of_tendsto' ly fun _ => by positivity))
    have sum := rlen_eq_rlen_inf_ker_add_rlen_map (θ.span F) (θ.span W).mkQ
    have : FinLen Λ ↥(θ.span F ⊔ θ.span W) := have := θ.finLen pos' one ⟨D, top⟩ fun _ => le_rfl; .of_le (moduleLength_mono (sup_le (θ.span_mono lF) (θ.span_mono lW)))
    have both := rlen_eq_rlen_inf_ker_add_rlen_map (θ.span F ⊔ θ.span W) (θ.span W).mkQ
    rw [Submodule.ker_mkQ] at sum both
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq, inf_eq_right.2 le_sup_right] at both
    replace sup := sup.trans <| realLength_mono (B := θ.span F ⊔ θ.span W) <| θ.span_le fun v m q => by
      choose f hf w hw z using fun i u => Submodule.mem_sup.1 (m i u)
      rw [← show f + w = v from funext₂ z, map_add]
      exact Submodule.add_mem_sup (θ.pure_mem hf q) (θ.pure_mem hw q)
    have := (θ.finLen_and_rlen_span_eq pos' one B lim).2
    linarith
  refine meet ▸ (lim.sub ln).congr' ((st.and (good c)).mono fun i h => ?_)
  have all := (stage ⊤ (ripe i) (fun v => (Mod.good_congr (Mod.incl ..) ⟨Subtype.val_injective, fun f => ⟨⟨f, (Ideal.map_top _).ge trivial⟩, rfl⟩⟩).2 (h.2.1 v)) (cone _) _ (eq i)).2
  rw [inf_eq_left.2 ((lF i).trans (by rw [forms_nat]; simp)), dim,
    ord_of_isoOn (Y.O.incl _) (.of_bijective ⟨Subtype.val_injective, fun f => ⟨⟨f, (Ideal.map_top _).ge trivial⟩, rfl⟩⟩)] at all
  dsimp only
  rw [← sub_div, all, h.1.2, vol, ← (isAdditive_ord K).sub_add_quot Y.O.onUniv ((J i).map (ρ).ring), dot_def, twist_mul]
  simp [mul_add]

theorem tendsto_jets {N : G.I → ℕ} {s : S.ι → ℕ} (hu : L.u = (N · • s)) {𝒩 : Ultrafilter ℕ} (lim : Tendsto N G.filter 𝒩) (pos : ∀ i, 0 < N i) (ps : ∀ k, 0 < s k) (R : Roomy X a)
    (m : ∀ i, E.Models a (L.u i) (M i)) {w : List ℕ} (big : ∀ d ∈ w, 2 * a ≤ d) (long : Y.dim < w.length) :
    Tendsto (fun i => twist (b • e'.unit (L.u i)) (ord K ((ρ).pull ((jetsOf X (L.u i) a w).obj (M i)))) ⬝ ord K (Y.O.quot ((J i).map (ρ).ring)) /
      S.vol (L.u i ·) ^ (E.word.length + w.length + 1)) G.filter (𝓝 (Finsupp.linearCombination ℝ (fun E => E.hilbert 𝒩 s (b + a) - L.meet X Q (times L Q J (b + a : ℕ)) (b + a) E)
        ((w.map (Ord.jet 𝒩 s)).prod (.single E 1)) / (∏ k, (S.factor k).d.factorial : ℝ) ^ w.length)) := by
  have large : ∀ᶠ n in 𝒩, 0 < n := (lim.frequently (.of_forall pos)).eventually
  have hilbert (E : Ord X) := (tendsto_hilbert large ps E (b + a)).comp lim
  have val (E : Ord X) (M : G.I → X.Mod) (ripe : ∀ i, Ripens Y (L.u i) a 0 E (M i)) := tendsto_meet (f := E.hilbert 𝒩 s (b + a)) H K one T good ripe
    (by rw [hu]; exact hilbert E)
  generalize L.meet X Q (times L Q J (b + a : ℕ)) (b + a) = f at val ⊢
  generalize L.u = u at val m hu ⊢
  subst hu
  refine Valuation.jets_of (l := G.filter) (V := fun n M r => Tendsto (fun i => twist (b • e'.unit (N i • s)) (ord K ((ρ).pull (M i))) ⬝ ord K (Y.O.quot ((J i).map (ρ).ring)) /
    S.vol ((N i • s) ·) ^ (n + 1)) G.filter (𝓝 r)) ⟨fun s a b => (b.sub a).congr fun i => ?_, fun {_ _ E F _ _ _ n} nice iso _ a b => (a.mul b).congr fun i => ?_⟩ lim pos ps R _
    (fun n E i => Ripens Y (N i • s) a n E) (fun _ i => R.ripens_unit (Nat.mul_pos (pos i) <| ps ·)) (fun _ _ i _ _ => R.ripens_omega H (Nat.mul_pos (pos i) <| ps ·))
    (by simpa using val) (fun i => (m i).imp fun _ h => ⟨h, ((IsSmooth.out (X := Y)).regular.projDimLE _).mono (by simp) (by omega), by omega⟩) big
  · obtain ⟨_, _, t⟩ := (s i).out
    have := (s i).middle.finite
    simp [(H.reduces X e').ord_add K t.out t.zero ((s i).right.clean Y H) .of_finite, add_div]
  · have := (nice i).1.finite
    rw [ord_congr (M := (ρ).pull (F i)) ((ρ).pullFunctor.mapIso (iso i) ≪≫ (ρ).pullPi _), (isAdditive_ord K).pi fun _ => Mod.onUniv _]
    simp [-nsmul_eq_mul]; ring

end GaussianVarieties.Fibre
