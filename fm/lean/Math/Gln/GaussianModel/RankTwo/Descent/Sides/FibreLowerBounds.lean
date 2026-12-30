import Gln.GaussianModel.RankTwo.Descent.Sides.LatticePlacement

namespace RankTwoForms.Descent.Presented.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Points ValuedField Image Sides
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Y : Presented K S}
  (M : Y.Fibre f) (Q : Quadrics S f)

structure _root_.RankTwoForms.Descent.Sides.Part (s : Multiset Member) (F : Samp K.Res Q.P) where
  T : Set Site
  countable : T.Countable
  A : Ω.Sub Unit
  a : Q.P → K.Sub Unit
  C : K.Res.Sub Unit
  on_A : On T A
  on_a (z) : On T (a z)
  on_C : On T C
  sys : Maass.sys ⊤ A = S.prod s
  values : Q.Values Q.w (fnOver S f A) a
  plain : sampledSystem₂ ⊤ a = Q.plain s
  part : sampledSystem₂ C (fun z => red (a z)) = F

variable {Q} {s s' : Multiset Member} {F F' : Samp K.Res Q.P} {Λ Λ' h H e ε τ : ℝ} {T₀ : Set Site}

instance (V : Sides.Part Q s F) : HasLim V.a := .of_on V.countable V.on_a

theorem _root_.RankTwoForms.Descent.Sides.Part.corank (V : Sides.Part Q s F) : 1 - rk V.A = (S.prod s).rank := by simp [← V.sys, excess_of_ge₂]

@[simps] def _root_.RankTwoForms.Descent.Sides.Part.mul (V : Sides.Part Q s F) (W : Sides.Part Q s' F') (d : Disjoint V.T W.T) : Sides.Part Q (s + s') (F * F') where
  T := V.T ∪ W.T
  countable := V.countable.union W.countable
  A := V.A ⊔ W.A
  a z := V.a z ⊔ W.a z
  C := V.C ⊓ W.C
  on_A := by sites [V.on_A, W.on_A]
  on_a z := by sites [V.on_a z, W.on_a z]
  on_C := by sites [V.on_C, W.on_C]
  sys := by simpa [V.sys, W.sys] using (sys_mul_of_disjoint d (Class.top _) V.on_A (Class.top _) W.on_A).symm
  values := by simpa only [fnOver_sup] using Tracks.sup V.values W.values
  plain := by simpa [V.plain, W.plain] using (sampled_mul_of_disjoint d (Class.top _) V.on_a (Class.top _) W.on_a).symm
  part := by
    simpa only [V.part, W.part, fun z => red.map_sup_of_indep (On.indep_compl (V.on_a z) (On.compl (W.on_a z) d))] using
      (sampled_mul_of_disjoint d V.on_C (fun z => red.on (V.on_a z)) W.on_C fun z => red.on (W.on_a z)).symm

def Reaches (V : Sides.Part Q s F) (Λ h : ℝ) : Prop := ∀ ⦃N N' J : K.Sub Unit⦄ ⦃R B δ⦄ ⦃T : Set Site⦄, T.Countable → Disjoint (M.sites ∪ V.T) T →
  On T R → On T B → GraphIso R ⊥ N ⊥ N' → M.Takes J (V.A ⊔ B) δ →
    Y.unit * (h * exc (Fun.const K N) (fnOver S f B) - Λ * δ) ≤ exc (red M.source ⊓ V.C ⊓ red N') (red (R.relImage (M.basis.relImage J)))

variable {M}

theorem Fills.reaches {V : Sides.Part Q s F} {T m U} (k : M.Fills Q (M.sites ∪ T) (red M.source ⊓ V.C) V.A Λ m e) (o : On T V.A) (sub : T ⊆ V.T)
    (off : Disjoint M.sites V.T) (W : Sides.Part Q s' F') (off' : Disjoint M.sites W.T) (d : Disjoint V.T W.T) (u : MeasurableSet U) (l : 0 ≤ Λ) :
    M.Reaches (V.mul W d) Λ ((S.prod s).rank * ((S.prod s').rank * ((∫ x in U, m x) - e) - Λ * Q.above U fun z => (S.prod s').rank - F'.rank z)) := by
  intro N N' J R B δ T' c dis r oB i t
  simp only [Sides.Part.mul_T, Sides.Part.mul_A, Sides.Part.mul_C] at dis t ⊢
  obtain ⟨a, _, va, oa⟩ := Q.generic.exists_values_on (fnOver_mem S f V.A) ((fnEmb S f).on o)
  obtain ⟨b, _, vb, ob⟩ := Q.generic.exists_values_on (fnOver_mem S f B) ((fnEmb S f).on oB)
  have n : On T' N := i.source ▸ Class.map _ r
  have n' : On T' N' := i.target ▸ Class.map _ r
  have := W.on_A; have := W.on_C
  have key := k U N N' J R (W.A ⊔ B) a (fun z => W.a z ⊔ b z) (W.C ⊓ red N') ⊥ δ (W.T ∪ T') u (W.countable.union c) (by sites) (by sites) (by sites)
    (fun z => On.mono (oa z) (Set.subset_sdiff.2 ⟨Set.subset_union_right, (off.mono_right sub).symm⟩)) (fun z => by sites [W.on_a z, ob z]) (by apart) (by sites) i va
    (by simpa only [fnOver_sup] using Tracks.sup W.values vb) inf_le_right bot_le (by rwa [← sup_assoc])
  have e₁ : exc (Fun.const K N) (fnOver S f (W.A ⊔ B)) = (S.prod s').rank * exc (Fun.const K N) (fnOver S f B) := by
    have := excess_inf_sup_of_on_compl₂ (S := W.T) (N := ⊤) (A := fnEmb S f W.A) (N' := Fun.const K N) (A' := fnEmb S f B) (by apart) (by apart) (by apart) (by apart)
    simpa [← W.corank, excess_of_ge₂, fnEmb_apply, fnOver_sup] using this
  have e₂ (z) : F'.rank z * (sampledSystem₂ N b).rank z ≤ exc (W.C ⊓ red N') (red (R.relImage (W.a z ⊔ b z))) := by
    have := W.on_a z; have := ob z
    grw [sup_comm, relImage_sup_le i r (ob z) (by sites), sup_comm, red.map_sup_of_indep (by sites),
      excess_inf_sup_of_on_compl₂ (S := W.T) (by apart) (by apart) (by apart) (by apart), (Samp.iso_sampled_relImage i b).rank_eq, ← Samp.rank_map (sampledSystem₂ N' _) red,
      Samp.map_sampled_of_le _ fun _ => relImage_le i _, ← congrArg (·.rank z) W.part]
    simp
  have e₃ := ((((Sample.evaluates_sys vb N).hasRank Q.generic).map red).restrict (Q.plane ⁻¹' U)).mean_mul F'
  have e₄ := (Q.above U).mono e₂
  rw [Samp.rank_mul', Sys.rank_sys, Samp.rank_map] at e₃
  simp only [e₁, V.corank, inf_bot_eq, sup_bot_eq, Weight.map_sub, Weight.const, excess_eq_zero₂.2 bot_le, ← inf_assoc] at key ⊢
  have := Y.pos; have := (S.prod s).rank_nonneg
  linear_combination key + Y.unit * (S.prod s).rank * Λ * (e₃.symm.trans_le e₄)

variable {X : Sys (Fun K)} {C : Y.Copy X T₀} {x : Q.P → K.Sub Unit} [HasLim x]

theorem isLattice_copy (sub : M.sites ⊆ T₀) (v : Q.Values Q.w C.𝒜 x) : Q.IsLattice Q.w X (sampledSystem₂ (M.source ⊓ C.G) fun z => M.basis.relImage (x z)) := by
  have i : Indep M.basis C.G := by sites [M.on_basis, C.on_G, C.off]
  refine ⟨_, by simpa only [C.sys] using Sample.evaluates_sys v (Y.source ⊓ C.G), ?_⟩
  have := Samp.iso_sampled_relImage (graphIso_inf_pow M.iso i) x
  simp only [inf_pow_relImage M.iso i, pow_unit] at this
  rwa [sampled_congr (A' := fun z => M.basis.relImage (x z) ⊓ C.G) (A := fun z => M.basis.relImage (x z)) fun _ => by ac_rfl]

theorem Reaches.transport {V : Sides.Part Q s F} (k : M.Reaches V Λ h) (off : Disjoint M.sites V.T) (sub : M.sites ∪ V.T ⊆ T₀) (vx : Q.Values Q.w C.𝒜 x)
    (ox : ∀ z, On (Y.sites ∪ C.T) (x z)) (lx : ∀ z, x z ≤ Y.source ⊓ C.G) {t} {O : C.Side f t τ e} {J} (c : O.Common M.Takes ⊤ V.A H ε J) {T}
    (lat : Q.IsLattice Q.w (sysOver S f (Maass.sys O.N O.A)) T) (l : 0 ≤ Λ') :
    letI L := (sampledSystem₂ (M.source ⊓ C.G) (fun z => M.basis.relImage (x z)) * T).map red
    (L * (Q.plain s).map red).hull Q.w Λ' + Y.unit * O.ρ * (h - Λ * ε * (S.prod s).rank) ≤
      (L * F).hull Q.w Λ' + exc O.N O.A * X.rank * (S.prod s).rank * (O.κ * H + Λ' * ε) := by
  have kN : S.const O.N := by obtain ⟨B, b, e⟩ := O.box; exact (Sys.over_sys.1 (e ▸ Sys.Over.prod fun i _ => b.over i)).1
  obtain ⟨N, eN⟩ : ∃ N, fn S f O.N = Fun.const K N := ⟨_, fnOver_const S f kN⟩
  have n : On O.T N := (Fun.const K).on_iff.1 (by rw [← eN]; exact (fnEmb S f).on O.on_N)
  rw [sysOver_sys, show fnOver S f O.N = _ from eN] at lat
  have big := (M.countable.union V.countable).union C.countable
  obtain ⟨T', b, N', R, ct, dis, le, ob, r, i, vb, rfl⟩ := place_lattice lat n ((fnEmb S f).on O.on_A) O.countable big (by sites [O.off])
  have : HasLim b := .of_on ct ob
  have n' : On T' N' := i.target ▸ Class.map _ r
  have w : On M.sites M.source := M.iso.target ▸ Class.map _ M.on_basis
  have := C.off; have := O.on_B; have := C.on_G; have := M.on_basis; have := M.subset; have := V.on_C
  have ind : Indep R C.G := by sites
  have low := k (T := C.T ∪ T') (C.countable.union ct) (by sites) (by sites) (by sites) (graphIso_inf_pow i ind) c.right
  have ρ := O.rank
  rw [eN, inf_comm, ← Hom.map_inf] at ρ
  have v : exc ⊤ V.A = (S.prod s).rank := by simp [← V.sys]
  simp only [inf_pow_relImage i ind, pow_unit, show exc _ (fnOver S f O.B) = _ from ρ, v] at low
  have j : J ≤ C.G := ((Fun.const K).le_iff.1 (c.le.trans inf_le_left)).trans inf_le_right
  rw [inf_eq_left.2 (relImage_le_of_indep i ind (relImage_le_of_indep M.iso (by sites) j)), red.map_inf_of_indep (by sites)] at low
  have prod {D} (_ : On V.T D) : (sampledSystem₂ (M.source ⊓ C.G) (fun z => M.basis.relImage (x z)) * sampledSystem₂ N' fun z => R.relImage (b z)).map red * sampledSystem₂ D (fun z => red (V.a z)) =
      sampledSystem₂ (red (M.source ⊓ C.G) ⊓ red N' ⊓ D) fun z => red (M.basis.relImage (x z)) ⊔ red (R.relImage (b z)) ⊔ red (V.a z) := by
    rw [Samp.map_mul, Samp.map_sampled_of_le _ fun _ => relImage_le i _,
      Samp.map_sampled_of_le _ fun z => (relImage_mono le_rfl (lx z)).trans (relImage_inf M.iso (by sites)).le,
      sampledSystem_mul (S := M.sites ∪ C.T) (by apart) (fun z => by have := ox z; apart) (by apart) (fun z => by have := ob z; apart),
      sampledSystem_mul (S := M.sites ∪ C.T ∪ T') (by apart) (fun z => by have := ox z; have := ob z; apart) (by apart) fun z => by have := V.on_a z; apart]
  have e₁ := prod (Class.top _)
  have e₂ := prod V.on_C
  rw [V.part] at e₂
  have e₃ : (Q.plain s).map red = sampledSystem₂ ⊤ fun z => red (V.a z) := by rw [← V.plain, Samp.map_sampled_of_le _ fun _ => le_top, Lax.map_top]
  have key := hull_add_rankModulo_le (w := Q.w) (inf_le_left (a := red (M.source ⊓ C.G) ⊓ red N') (b := V.C)) l (red (R.relImage (M.basis.relImage J)))
    fun z => red (M.basis.relImage (x z)) ⊔ red (R.relImage (b z)) ⊔ red (V.a z)
  have co : exc (red (M.source ⊓ C.G) ⊓ red N') (red (R.relImage (M.basis.relImage J))) ≤ O.κ * exc O.N O.A * X.rank * (S.prod s).rank * H := by
    have := c.corank
    rw [inf_top_eq, eN, ← Hom.map_inf, Emb.excess_hom_eq, v] at this
    grw [← red.map_inf_of_indep (by sites), red.excess_spec_le, inf_comm, ← relImage_inf i (by sites), excess_relImage_le, inf_comm, inf_assoc,
      ← relImage_inf M.iso (by sites), excess_relImage_le, ← inf_assoc, this]
  have left : Q.w.share (fun z => red (M.basis.relImage (x z)) ⊔ red (R.relImage (b z)) ⊔ red (V.a z)) (red (R.relImage (M.basis.relImage J))) ≤
      ε * exc O.N O.A * X.rank * (S.prod s).rank := by
    have := c.left
    simp only [fn, Hom.map_sup, v] at this
    refine le_trans ?_ ((Q.generic.share_eq (Tracks.sup vx (Tracks.sup vb V.values)) J).trans_le this)
    refine Q.w.mono fun z => ?_
    beta_reduce
    have := ox z; have := ob z; have := V.on_a z
    grw [← red.map_sup_of_indep (by sites), ← red.map_sup_of_indep (by sites), red.excess_spec_le, ← excess_relImage_le M.basis J, ← excess_relImage_le R (M.basis.relImage J),
      relImage_sup_le (T := M.sites ∪ C.T) M.iso (by sites) (by sites) (by sites), sup_left_comm, relImage_sup_le i r (ob z) (by sites), sup_left_comm, sup_assoc]
  rw [e₂, e₃, e₁, Samp.hull_sampled _ _ _ l, Samp.hull_sampled _ _ _ l, inf_top_eq]
  rw [show red M.source ⊓ V.C ⊓ (red N' ⊓ red C.G) = red (M.source ⊓ C.G) ⊓ red N' ⊓ V.C by rw [red.map_inf_of_indep (by sites)]; ac_rfl] at low
  linear_combination key + low + co + Λ' * left

end RankTwoForms.Descent.Presented.Fibre
