import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Model.UniformSections

noncomputable section

namespace SteinbergForms.Definite.Wang.Coordinates

open NumberField GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM SteinbergForms.Model Length

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large]
  {E : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E} {T : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝔊 : GroundField T 𝒱}

set_option maxHeartbeats 800000 in
theorem exists_placed {X : Variety 𝔊.K 𝔾 Lam.Point} (Λ : Tower X) (frames : X.frames = Lam.frames 𝔊.K) (nhd : X.nhd ⊆ Set.range LeafGroup.toTranslationGroup)
    (forms : Λ.v.toGround.HasForms Gd.finite) (sep : C.Separates 𝔰.patterns) {z t} (𝒟 : HasTurns 𝔊.K 𝔊.deep.num z t)
    (vertex : z ∈ SteinbergRankThree.Half.region Hs₂ 0) (fit : t ∈ fits {column}) (c : SitedFieldEmbedding E (FieldUltrapower (hyperfilter ℕ) 𝔊.K))
    (values : ∀ (i : 𝔰.Index) (s : Width), s.Pos → ∀ g ∈ fits {column}, c (𝔰.value i.1 (g * (label i.2 s).1, (label i.2 s).2)) =
      ulim _ fun j => (i.1.1.map 𝔊.const.toSitedFieldEmbedding).value (special 𝔊.K 𝔊.deep.num (t * g) i.2 (ratio j * s))) :
    ∃ 𝔓 : 𝔰.Placed Λ.v, 𝔓.const = Λ.ext.emb.comp c ∧ ∀ κ, IsTurn κ → ∀ p (h h' : {h // Plain h ∧ modulus h = 1}) (s : Width), s.Pos → h'.1 = κ * h →
      Λ.v.act (address κ)⁻¹ (𝔓.B (p, h) s) = 𝔓.B (p, h') s := by
  have := C.neBot_typical
  obtain ⟨𝒰, le⟩ := exists_ultrafilter_le _ (h := this)
  have typ := tendsto_iff_comap.2 (le.trans inf_le_left)
  obtain ⟨x, const, coord⟩ := 𝔰.exists_point (tendsto_iff_comap.2 (le.trans inf_le_right))
  let pt (y : G) := Λ.ext.pt fun _ => Lam.place (G.toGc y) z
  have generic : Tendsto (fun y => pt (Full.toG y.1)) 𝒰.toFilter Λ.S.generic := Λ.ext.tendsto_generic.comp <| (Variety.Ext.ofFull Λ.L).tendsto_generic.comp <|
    (Deform.tendsto_typical frames Λ.limitOf ratio_pos Λ.limits vertex).comp typ
  obtain ⟨σ, lim⟩ := Λ.v.exists_limit_emb generic
  have mem ⦃ι : Type⦄ [Finite ι] (Y : Lin.Sub _ ι) : Λ.v.const (Λ.ext.emb Y) := Λ.faithful.const_eq.ge (SitedFieldEmbedding.range_self ..)
  have sub := (Λ.frames_eq.trans Λ.faithful.frames_eq).ge
  have top := Λ.ext.exists_top Λ.L.isFull_full sub
  have smul (u y : G) : LeafGroup.toTranslationGroup (G.toGc u) • pt y = pt (y * u⁻¹) := (map_smul Λ.ext.pt ..).symm.trans (congrArg _ (funext fun _ => by simp [Lam.place, mul_smul]))
  have turned (u : Gd) (y) : u • pt y = Λ.ext.pt fun _ => u • Lam.place (G.toGc y) z := (map_smul Λ.ext.pt ..).symm
  let I := {g : NormOneGroup D FullAdeleRing // g.1 ∈ fits {column}} × {u // G.toGc u ∈ realFactor.rotations} × {κ // IsTurn κ}
  let one : I := (⟨1, one_mem _⟩, ⟨1, map_one G.toGc ▸ one_mem _⟩, ⟨1, turn_one⟩)
  have : Nonempty I := ⟨one⟩
  let τ (k : I) : PartialFieldEmb Λ.v.field _ := σ.comp (Λ.v.act ((address k.2.2)⁻¹ * LeafGroup.toTranslationGroup (G.toGc (k.2.1 * Full.toG k.1)))) fun _ _ _ => Λ.v.act.mem _
  let b (i : 𝔰.Index) (s) (k : I) := ulim 𝒰 fun y => Λ.ext.emb (c (𝔰.value i.1 ((y.1 * k.1.1⁻¹).1 * k.2.2.1 * (label i.2 s).1, (label i.2 s).2)))
  choose R countable on using fun p : 𝔰.patterns => p.1.exists_on
  have onB (i s k) : On (R i.1) (b i s k) := on_ultralimit <| .of_forall fun _ => Λ.ext.emb.on <| c.on <| 𝔰.incl.on_iff.1 <|
    𝔰.incl_value .. ▸ on_cmValue C (countable _) (on _) ..
  have key (p) : ∃ N : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ h, ∃ V ∈ 𝓝 (1 : Gd), ∃ w ∈ Set.Icc (ε ^ N) (ε ^ N)⁻¹, ∀ s : Width, s.Pos → ∃ U ∈ Λ.v.frames, U.width = w • s ∧
      U.space = ⊤ ∧ Disjoint (R p) U.sites ∧ ∃ Y, Λ.v.const Y ∧
        ∀ k, Sections (G := 𝔾) (fun ψ => τ k (U.K Λ.v.pt (s • ψ))) V w (ε ^ N) ε (τ k Y) (b (p, h) s k) := by
    refine (exists_limit 𝒟 vertex fit frames (p := p.1.map 𝔊.const.toSitedFieldEmbedding) (𝔰.level p.2) (countable p)
      ⟨fun a => 𝔊.const.toSitedFieldEmbedding.on ((on p).mark a), fun V => 𝔊.const.toSitedFieldEmbedding.on ((on p).label V)⟩ _ Nat.hyperfilter_le_atTop).imp
        fun N e => e.mono fun ε ⟨w, q, k⟩ h => ?_
    obtain ⟨V, m, k⟩ := k h h.2.1 h.2.2
    refine ⟨V, m, w, q, fun s pos => ?_⟩
    obtain ⟨U, m, width, space, off, Y, k⟩ := k s pos
    replace m := Λ.L.subset_full (Λ.limits.ge m)
    refine ⟨_, sub ⟨U, m, rfl⟩, (Λ.ext.width_eq m).trans width, by rw [Λ.ext.space_eq m, space, Lax.map_top], (Λ.ext.sites_eq m).symm ▸ off, _, mem Y,
      fun ⟨g, u, κ, turn⟩ => ?_⟩
    have (ψ : Cell 𝔾) : HasLim fun y : {y : NormOneGroup D FullAdeleRing // G.realPart y = 1} => (Λ.ext.frame U).K ((address κ)⁻¹ • pt (Full.toG y * (u * Full.toG g)⁻¹)) (s • ψ) :=
      .of_on (Frame.countable _) fun _ => Frame.on_K ..
    convert Sections.ulim (𝒰 := 𝒰) (K := fun y ψ => (Λ.ext.frame U).K ((address κ)⁻¹ • pt (Full.toG y * (u * Full.toG g)⁻¹)) (s • ψ)) (Y := Λ.ext.emb Y)
      (B := fun y => Λ.ext.emb (c (𝔰.value p ((y.1 * g.1⁻¹).1 * κ * (label h s).1, (label h s).2))))
      ((((tendsto_mul_typical (u * Full.toG g)⁻¹).comp typ).eventually (k κ turn)).mono fun y k => ?_) using 1
    · exact funext fun ψ => lim (Λ.v.values_act (Λ.v.values_K (sub ⟨U, m, rfl⟩) _) _) (by simpa only [mul_smul, smul, dist_self] using tendsto_const_nhds)
    · exact lim (Λ.v.values_act (Λ.v.values_const (mem Y)) _) (by simp)
    have f : (y.1 * g.1⁻¹).1 ∈ fits {column} := mul_mem (fits_of_finite y.2 _) (inv_mem g.2)
    simp only [turned, Λ.ext.K_eq m, values (p, h) s pos _ (mul_mem f ((turn_plain turn).fits _))]
    exact (Sections.map_iff (Λ.ext.emb.toPartialFieldEmb ⊤) (fun _ => .intro) .intro .intro).2
      (k _ u.1⁻¹ f (by simpa only [map_inv] using inv_mem u.2) (by simp [mul_assoc]))
  have (i : 𝔰.Index) (s : Width) (pos : s.Pos) : ∃ B, Λ.v.field B ∧ ∀ k, τ k B = b i s k := by
    obtain ⟨N, k⟩ := key i.1
    refine Λ.v.exists_function top τ (countable i.1) (onB i s) ((k.and eventually_mem_nhdsWithin).mono fun ε ⟨k, e⟩ => ?_)
    obtain ⟨V, m, w, q, k⟩ := k i.2
    exact ⟨V, m, w, (pow_pos e.out N).trans_le q.1, _, pow_pos e.out N, s, pos, k s pos⟩
  choose! B field eq using this
  refine ⟨⟨Λ.ext.emb.comp c, fun _ _ _ => mem _, 𝒰, _, generic, σ, lim, x, const, B, fun p => ⟨fun _ => field _ _, (key p).imp fun N k => k.mono fun ε k h => ?sections⟩,
    fun {u} i s pos m => ?fixed, fun {g} i s pos f => ?special, sep, forms, Λ.trivial, top, Λ.ext.nhd_eq.trans_subset (Λ.limitOf.nhd_eq.trans_subset nhd)⟩, rfl,
    fun κ turn p h h' s pos e => ?turn⟩
  case sections =>
    refine (k h).imp fun V => .imp_right <| .imp fun w => .imp_right fun k s pos => ?_
    obtain ⟨U, m, width, space, off, Y, c, k⟩ := k s pos
    have f := field (p, h) s pos
    have o : On (R p) (B (p, h) s) := (on_iff (countable p)).2 fun g e => ((τ one).eq_iff (Λ.v.field.perm_mem g f) f).1 <| by
      rw [(τ one).map_perm g f, eq _ s pos one]; exact On.fixed (onB (p, h) s one) e
    exact ⟨U, m, width, space, On.mono o off.subset_compl_right, Y, c,
      (Sections.map_iff (τ one) (fun _ => Λ.v.field_K m _) (Λ.v.const_le c) f).1 (eq _ s pos one ▸ k one)⟩
  case fixed =>
    obtain ⟨g, e⟩ := G.toGc_surjective (realFactor.incl u)
    refine (σ.eq_iff (Λ.v.act.mem _ (field i s pos)) (field i s pos)).1 ?_
    simpa [τ, one, e, Gd.real_apply, Λ.v.act.one_apply (field i s pos)] using (eq i s pos (one.1, ⟨g, u, m, e.symm⟩, one.2.2)).trans (eq i s pos one).symm
  case special => simpa [τ, one, b, Scope.plain, coord, mul_assoc] using eq i s pos (⟨g, f⟩, one.2)
  case turn =>
    have same : b (p, h) s (one.1, one.2.1, ⟨κ, turn⟩) = b (p, h') s one := by simp only [b, one, label, e, Model.dilate_comm, one_mul, mul_assoc]
    refine (σ.eq_iff (Λ.v.act.mem _ (field _ s pos)) (field _ s pos)).1 ?_
    simpa [τ, one, Λ.v.act.one_apply (field (p, h') s pos)] using (eq _ s pos _).trans (same.trans (eq _ s pos one).symm)

end SteinbergForms.Definite.Wang.Coordinates
