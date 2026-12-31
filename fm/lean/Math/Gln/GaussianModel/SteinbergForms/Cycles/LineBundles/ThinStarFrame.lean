import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StarSequenceMerging

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Stars Stage
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J : Type} [MulAction G P] [Fintype J] [DecidableEq J] {S : Variety Ω G P} [S.Smooth]
  (v : Vars Unit S) {𝒰 : Ultrafilter ℕ} (free : (𝒰 : Filter ℕ) ≤ atTop) {T M : Frame Ω G P} {L : J → Frame Ω G P} {U : Set Site} {ε : ℝ}

theorem eventually_forall_of_seq {p : ℕ → P → Prop} (h : ∀ x : ℕ → P, ∀ᶠ i in 𝒰, p i (x i)) : ∀ᶠ i in 𝒰, ∀ x, p i x := by
  cases isEmpty_or_nonempty P; simp
  by_contra n
  obtain ⟨x, k⟩ := skolem.1 ((Ultrafilter.eventually_not.2 n).mono fun _ => not_forall.1)
  exact Ultrafilter.eventually_not.1 k (h x)

@[simps] def single (T : Frame Ω G P) : Tuple Ω G P Unit := ⟨fun _ => T, Subsingleton.pairwise⟩

omit [Complete Ω] [IsRich Ω] in
theorem sites_single : (single T).sites = T.sites := by simp [Tuple.sites, Set.iUnion_const]

variable (fam : S.IsFamily (Option.elim' T L)) (mem : ∀ j, Option.elim' T L j ∈ v.frames) (m : M ∈ v.frames) (w : M.width = T.width + ∑ j, (L j).width)
  (u : U.Countable) (sub : ∀ j, (Option.elim' T L j).sites ⊆ U) (sub' : M.sites ⊆ U)

omit [IsRich Ω] [S.Smooth] [DecidableEq J] in
include m w in
theorem fits_total {j ψ} (f : S.Fits (Option.elim' T L j) ψ) : S.Fits M ψ := f.of_width_le (v.subset m) <|
  (Finset.single_le_sum (f := (Option.elim' T L · |>.width)) (fun _ _ => (Frame.width_pos _).le) (Finset.mem_univ j)).trans ((Fintype.sum_option _).trans w.symm).le

include fam mem m w u sub sub'

set_option maxHeartbeats 600000 in
theorem exists_local {α : ℕ → J → Cell G} (t : Tendsto α 𝒰 (Filter.pi fun _ => G.thin)) (fine : ∀ a i, (v.stage free).Fine i (L a).width (α i a)) :
    ∃ (n : ℕ → ℕ) (C : Ω.Sub Unit) (C' : ℕ → Ω.Sub Unit) (f : ∀ i, Ω.Map (Unit × Fin (n i)) Unit),
      (∀ i, (v.const C ∧ v.const (C' i) ∧ v.const (f i).graph) ∧ (On Uᶜ C ∧ On Uᶜ (C' i)) ∧ n i * rk C * (T.unit * Stars.jets L (α i)) = rk (C' i) * M.unit) ∧
      0 < rk (ulim 𝒰 C') ∧ (ulim 𝒰 fun i => (f i).image ((C ⊓ T.space ⊓ spaces L).pow _)) = ulim 𝒰 (C' · ⊓ M.space) ∧
      (ulim 𝒰 fun i => (f i).image ((C ⊓ T.space ⊓ spaces L ⊓ starRelations T L (α i)).pow _)) = ⊥ ∧ ∀ j (x : ℕ → P) ψ, S.Fits (Option.elim' T L j) ψ →
        (ulim 𝒰 fun i => (f i).image ((C ⊓ T.space ⊓ spaces L ⊓ (Option.elim' T L j).K (x i) ψ).pow _)) ≤ ulim 𝒰 fun i => M.K (x i) ψ := by
  obtain ⟨l, apart, hl⟩ := exists_leaves (X := v.stage free) (fun _ => ()) (T := fun a _ => L a) (fun a _ => mem a) fine (fun _ => tendsto_const_nhds) (fun _ _ => le_rfl)
    (L · |>.countable) (fam.sites.comp_of_injective (Option.some_injective _)) T.countable fun a => fam.sites (Option.some_ne_none a).symm
  have mt (j) : (single T).frame j ∈ v.frames := mem none
  let s : (v.stage free).Star J := ⟨l, apart⟩
  have off : Disjoint T.sites s.pad.sites := by simp [s, hl]
  have space (i) : s.pad.space i = spaces L := by simp only [s, Pad.prod_space, Leaf.space_eq, hl]; rfl
  have ker (i) : s.pad.ker i = kernels L (α i) (v.var ()).pt := by simp only [s, Pad.prod_ker, Leaf.ker_eq, hl]; rfl
  have tie (i) : s.starSequenceRelations (v.root free _ mt) i = starRelations T L (α i) := by simp only [s, Star.starSequenceRelations, Star.starSequenceFrame, hl]; rfl
  have size (i) : ∏ a, (s.starSequenceFrame i a).size = Stars.jets L (α i) := by simp only [FrameWithGenericSections.size, Star.starSequenceFrame, s, hl]; rfl
  have wide : s.width () = ∑ j, (L j).width := by simp [Star.width, s, hl]
  clear_value s; clear hl
  obtain ⟨N, n, wn, dn⟩ := v.toGround.exists_frame_off (u.union s.pad.countable) M.width_pos
  obtain ⟨Z, z, inf, dz⟩ := exists_spare (N.countable.union (u.union s.pad.countable))
  obtain ⟨W⟩ : Nonempty (v.toGround.Power 𝒰) := inferInstance
  obtain ⟨R⟩ : Nonempty (v.stage free).Roots := inferInstance
  obtain ⟨D, cd, dense⟩ := exists_cells W.variety
  have := cd.to_subtype
  let e := v.toExtends free W.isLim
  have up {T} (m : T ∈ v.frames) : W.ext.frame T ∈ W.ground.frames := ⟨T, m, rfl⟩
  have mm (j) : (single (W.ext.frame M)).frame j ∈ W.ground.frames := up m
  have st {T} (m : T ∈ v.frames) := W.ext.sites_eq (v.subset m)
  choose π hπ on kπ using fun φ : D => e.toOver.exists_test (up n) inf (by rw [st n]; sites) () φ.1.star
  rw [st n] at on
  have := T.unit_pos; have := M.unit_pos
  have all := (N.countable.union z).union (u.union s.pad.countable)
  obtain ⟨C, cc, oc, rc⟩ := exists_rk_off (a := Unit) (t := M.unit / (M.unit + T.unit)) v.rich all (by positivity) (by rw [div_le_iff₀ (by positivity)]; simp; positivity)
  choose C' cc' oc' rc' using fun i => exists_rk_off (a := Unit) (t := s.pad.n i * Stars.jets L (α i) * (T.unit / (M.unit + T.unit))) v.rich all
    (by have := Stars.jets_nonneg L (α i); positivity) (by grw [← size, s.le_one, one_mul, div_le_iff₀ (by positivity)]; simp; positivity)
  have lim : rk (ulim 𝒰 C') = T.unit / (M.unit + T.unit) := rk_ultralimit_eq (by simpa only [rc', size, one_mul] using s.tendsto_size.mul_const (T.unit / (M.unit + T.unit)))
  obtain ⟨V, dv, cv, ov⟩ := On.exists_countable_family (X := Option.elim' C C') (Option.rec oc oc')
  obtain ⟨κ, _, x, hx, len⟩ := s.exists_widthVolume_le_len_row (v.root free _ mt)
  have wd : (v.root free _ mt).width + s.width = (e.toOver.root mm).width :=
    funext fun _ => ((W.ext.width_eq (v.subset m)).trans (w.trans (congrArg _ wide.symm))).symm
  obtain ⟨f, hf, onto, test⟩ := Merges.exists_seq (c' := fun _ => C) (c := ulim 𝒰 C') (π := Option.elim' 1 π)
    ⟨wd, hx, wd ▸ len, ⟨N.countable.union z, cv⟩, by rwa [Vars.root_sites, sites_single], by rw [Vars.root_sites, Over.root_sites, sites_single, sites_single, st m]; constructor <;> sites [show T.sites ⊆ U from sub none],
      ⟨⟨SubField.uprod_ultralimit (.of_forall cc'), on_ultralimit (.of_forall (ov <| some ·))⟩, SubField.uprod_ultralimit (.of_forall fun _ => cc), on_ultralimit (.of_forall fun _ => ov none)⟩,
      by rw [lim, rk_ultralimit_eq tendsto_const_nhds, rc]; simp [Tuple.unit, W.ext.unit_eq (v.subset m)]; ring⟩ (fun _ => ⟨cc, ov none⟩)
    (Roots.forms R.base.nonempty_forms.some).hasIsos (Option.rec ⟨op_one, op_one⟩ fun φ => ⟨hπ φ, on φ⟩) ⟨none, rfl⟩
  have sp (i) : ((v.root free _ mt).tuple i).space = T.space := by simp [Tuple.space]
  simp only [space, ker, tie, sp] at onto test
  refine ⟨s.pad.n, C, C', f, fun i => ⟨⟨cc, cc' i, (hf i).1⟩, ⟨by sites, by sites [oc' i]⟩, by rw [rc, rc']; ring⟩, by rw [lim]; positivity,
    onto.trans (by rw [Over.root_space, ultralimit_inf, ← (W.frame m).space]; simp [Tuple.space]; exact inf_comm ..), ?_, fun j x ψ fit => ?_⟩
  · have := test none (Z := fun _ => ⊥) (K := fun _ => ⊥) (by simp) (ultralimit_bot.trans_le bot_le) (by simp)
    rw [Op.ker_eq_bot.2 Function.injective_id, Root.Γ_bot] at this
    simpa only [bot_sup_eq, le_bot_iff] using this
  rw [← W.K_eq]
  refine dense (A := fun x ψ => ulim 𝒰 fun i => (f i).image ((C ⊓ T.space ⊓ spaces L ⊓ (Option.elim' T L j).K (x i) ψ).pow _))
    (fun _ _ _ _ => ultralimit_mono₄ (.of_forall fun _ => by gcongr)) (by simp only [Pi.smul_apply, Frame.K_smul, implies_true]) (fun φ d _ f₁ x χ ψ i₁ i₂ f₂ => ?_) x ψ (W.ext.fits fit)
  rw [W.ext.fits_iff (fam.mem j)] at f₁ f₂
  obtain ⟨δ, p, i₂⟩ := i₂.exists_between
  replace f₂ := f₂.mono (ψ.lower_le_self δ)
  have i₃ := ψ.inside_lower p
  generalize ψ.lower δ = φ' at *
  have fn {ψ} (f : S.Fits (Option.elim' T L j) ψ) := (fits_total v m w f).of_width_le (v.subset n) wn.ge
  have box : ∀ᶠ β in G.thin, N.D (Option.elim' T L j) φ' ≤ (Option.elim' T L j).K (v.var ()).pt β ⊔ N.K (v.var ()).pt φ.star := by
    filter_upwards [i₂.star.inGraphs] with β h
    rw [← Frame.D_star]; exact (Frame.D_le_box _ _ (v.var ()).pt h).trans (sup_le_sup inf_le_left inf_le_right)
  have k := test (some ⟨φ, d⟩) (Z := fun _ => N.D (Option.elim' T L j) φ') (K := fun _ => N.K (v.var ()).pt φ.star) (fun _ => On.inl (N.on_K ..))
    (by rw [Option.elim'_some, kπ, e.kernel_eq (up n) (fun _ => n) (W.frame n)]; rfl) <| by
      refine .and (.of_forall fun _ => v.const_D n (mem j) (by sites [sub j]) (fn f₂) f₂) ?_
      rcases j with _ | a
      · refine .of_forall fun _ => ?_
        filter_upwards [(tendsto_eval_pi (fun _ => G.thin) ()).eventually box] with β h
        grw [h]; simp [Vars.K, Vars.kernels, Vars.root, le_sup_of_le_left]
      filter_upwards [(tendsto_pi.1 t a).eventually box] with i h
      exact .of_forall fun _ => le_sup_of_le_left (h.trans (sup_le_sup_right (Finset.le_sup (f := fun a => (L a).K (v.var ()).pt (α i a)) (Finset.mem_univ a)) _))
  rw [Option.elim'_some, kπ, Over.Γ_kernel _ _ (up n) (by rw [sites_single, st m, st n]; sites) (W.ext.fits (fits_total v m w f₁)) (W.ext.fits (fn f₁)), Hom.map_inf] at k
  rw [single_frame, W.ext.D_eq (v.subset m) (v.subset n) (by sites), W.emb_eq, Frame.D_star, ← ulim_const_eq_ultrapowerDiagonal] at k
  replace k : _ ≤ ulim 𝒰 fun _ => N.D M φ := (le_inf_iff.1 k).2
  obtain ⟨c, h⟩ := exists_quotRank_image_le (T' := M) (fn f₂) f₂ (by sites [sub j]) i₁ i₃
  have rest {A} (l : A ≤ (Option.elim' T L j).space) : C ⊓ T.space ⊓ spaces L ⊓ A = C ⊓ (Finset.univ.erase j).inf (Option.elim' T L · |>.space) ⊓ A := by
    rw [inf_assoc C, show T.space ⊓ spaces L = (insert j (Finset.univ.erase j)).inf (Option.elim' T L · |>.space) from
      eq_of_forall_le_iff (by simp [spaces, Option.forall, -Finset.inf_insert]), Finset.inf_insert]; order
  replace k : (ulim 𝒰 fun i => (f i).image ((C ⊓ T.space ⊓ spaces L ⊓ N.D (Option.elim' T L j) φ').pow _)) ≤ ulim 𝒰 fun _ => N.D M φ :=
    k.trans' (ultralimit_mono₄ (.of_forall fun i => by grw [← le_sup_left]))
  rw [W.K_eq]; rw [ultralimit_le_iff] at k ⊢
  refine squeeze_zero (fun _ => exc_nonneg ..) (fun i => ?_) (by simpa only [zero_div] using k.div_const c)
  rw [rest (Frame.K_le ..), rest (Frame.D_le_right ..)]
  exact h (On.mono (hf i).2 (by sites)) (Class.inf _ (by sites [sub j]) (Class.finsetInf _ fun b m =>
    On.compl (Frame.on_space _) (by sites [sub b, fam.sites (Finset.ne_of_mem_erase m)]))) _

theorem thin_merge (cells : Finset (Cell G)) (p : 0 < ε) :
    ∀ᶠ α in Filter.pi fun _ : J => G.thin, ∃ m : v.toGround.Merge T L α M cells ε, On Uᶜ m.C ∧ On Uᶜ m.C' := by
  by_contra no
  have free := Nat.hyperfilter_le_atTop
  obtain ⟨B, b⟩ := (Filter.pi fun _ : J => G.thin).exists_antitone_basis
  choose α no i fine using fun i => ((not_eventually.1 no).and_eventually (Eventually.and (b.mem i)
    (eventually_pi fun a => (v.stage free).eventually_fine i (L a).width_pos))).exists
  have t := (b.tendsto i).mono_left free
  obtain ⟨n, C, C', f, h, pos, onto, zero, loc⟩ := exists_local v free fam mem m w u sub sub' t fun a i => fine i a
  obtain ⟨δ, rfl⟩ : ∃ δ, 7 * δ = ε := ⟨ε / 7, by ring⟩
  replace p : 0 < δ := by linarith
  have small {g : ℕ → ℝ} (h : Tendsto g (hyperfilter ℕ) (𝓝 0)) : ∀ᶠ i in hyperfilter ℕ, g i ≤ δ * (rk (C' i) * M.unit) :=
    (h.eventually_lt (((tendsto_rk_ultralimit _ C').mul_const _).const_mul _) (mul_pos p (mul_pos pos M.unit_pos))).mono fun _ => le_of_lt
  have peak : Tendsto (fun i => S.bound • ∑ a, (α i a).peak) (hyperfilter ℕ) (𝓝 0) := by
    simpa using (tendsto_finsetSum .univ fun a _ => Cell.tendsto_peak_thin.comp (tendsto_pi.1 t a)).const_smul S.bound
  have big : ∀ᶠ i in hyperfilter ℕ, G.vol M.width * (T.unit * Stars.jets L (α i)) ≤ rk (T.space ⊓ spaces L) := by
    cases isEmpty_or_nonempty J
    · simp [w, Stars.jets, spaces, T.rk_space, mul_comm]
    refine (((tendsto_finsetProd .univ fun a _ => (Cell.tendsto_area_thin.comp (tendsto_pi.1 t a)).const_mul _).const_mul _).const_mul _).eventually_le_const ?_
    have := excess_prod₂ fam.sites (fun _ => Frame.on_space _) (K := fun _ => ⊥) (by simp) .univ
    rw [show Finset.univ.inf _ = T.space ⊓ spaces L from eq_of_forall_le_iff (by simp [spaces, Option.forall])] at this
    simp only [Finset.sup_bot, excess_bot₂] at this
    simpa [this, -Fintype.prod_option] using Finset.prod_pos fun j _ => (Option.elim' T L j).rk_pos
  refine eventually_const.1 (show ∀ᶠ _ : ℕ in hyperfilter ℕ, False from ?_)
  filter_upwards [(tendsto_rk_ultralimit _ C').eventually_const_lt pos, big, small (ultralimit_eq_iff.1 onto), small (rk_eq_zero.2 zero ▸ tendsto_rk_ultralimit ..),
    eventually_all.2 fun k => (tendsto_pi_nhds.1 peak k).eventually_le_const (T.width_pos k),
    ((G.continuous_vol.tendsto _).comp (peak.const_add M.width)).eventually_le_const (u := G.vol M.width + δ) (by simpa),
    eventually_all.2 fun j => cells.eventually_all.2 fun ψ _ => eventually_imp_distrib_left.2 fun fit => (t.eventually (thin_excess_merging_le fam j (ψ := ψ) fit p)).and
      (eventually_forall_of_seq (p := fun i x => exc ((f i).image ((C ⊓ T.space ⊓ spaces L ⊓ (Option.elim' T L j).K x ψ).pow _)) (M.K x ψ) ≤ δ * (rk (C' i) * M.unit))
        fun x => small (ultralimit_le_iff.1 (loc j x ψ fit)))] with i pos big onto zero peak vol loc
  have s : S.IsStar T L (α i) := ⟨fam.mem none, peak, fun a => (fine i a).fits _ (mem a) rfl, fun a => fam.sites (Option.some_ne_none a).symm,
    fam.sites.comp_of_injective (Option.some_injective _)⟩
  refine no i (exists_merge u sub sub' (h i).1 (Class.inf _ (v.const_space (mem none)) (Class.finsetInf _ fun a _ => v.const_space (mem a))) (v.const_space m)
    (h i).2.1 pos (by simpa using (h i).2.2) big onto zero ((S.star_le s).trans ?_) fun j x ψ c f => ⟨fits_total v m w f, (loc j ψ c f).2 x, (loc j ψ c f).1 s x⟩)
  have := mul_nonneg T.unit_pos.le (Stars.jets_nonneg L (α i))
  grw [← vol, Function.comp, w, Finset.sum_add_distrib, ← Finset.smul_sum, add_assoc, Stars.jets]; exact le_of_eq (by ring)

end SteinbergForms.Twigs
