import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.Tensor
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.LineProduct
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.RationalSections
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Lifts.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Lifts.BasedLinesWide
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Main

namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling Generators
open Cover.Lengths (Reads)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {n N : ℕ} [n.AtLeastTwo] {w : Fin 2 → ℝ} {θ Θ γ δ e u ρ : ℝ} {ι : Type} {U : Set Site}

theorem Chart.exists_deficit_le (C : Chart n) (pw : ∀ k, 0 < w k) (t) : ∃ M : ℕ, ∀ {N θ x z} {a : Fin N → _}, (∀ j, C.IsForm w (a j)) → 0 ≤ θ → 0 ≤ x → x ≤ z → z ≤ t →
    θ * C.vol (z + w) - C.reach θ z w a ≤ M * (θ * C.vol (x + w) - C.reach θ x w a) := by
  let := C.datum
  refine (exists_colength_le C.Y (w := C.weight w) (fun k => mul_pos (C.scale_pos k) (pw _)) (C.weight (t + w))).imp fun M h N θ x z a form pθ px l k => ?_
  have e x : θ * C.vol (x + w) - C.reach θ x w a = len (lat (C.Y.frame _)) (ideal C.Y (C.weight w) a (C.weight (x + w)) ⊔ ball θ) := by
    rw [len_quot (IsRow.ideal_le (v := C.weight w) form _) pθ, (C.reach_eq form x).2]
    exact congrArg (fun u => θ * C.vol (x + w) - len (Finset.univ.sup fun j => (C.Y.act (.std n u) (C.div (x + w)) (a j)).act (ball 0)) (ball θ))
      (eq_sub_of_add_eq (C.weight.map_add x w).symm)
  rw [e, e]; exact h form θ _ _ (C.weight_mono (le_add_of_nonneg_left px)) (C.weight_mono (add_le_add l le_rfl)) (C.weight_mono (add_le_add k le_rfl))

variable {C : ι → Chart n} {Q : Common C} {X : Twigs Q}

theorem Stem.IsRationalFormOf.product_line_bound {S : Stem Q Θ δ} {T β p} {B : (C p).Pt → (C p).K.Sub (Fin N)} (h : S.IsRationalFormOf T β) (o : ∀ y, On U (B y)) (d : Disjoint U S.U) : letI := (C p).datum
    HasFewSections₂ (C p).Y ((Q.emb p T.space).pow _) (fun y => B y ⊔ (T.K β p y).pow _) ((C p).div w) ρ e → (C p).HasFewSections (fun y => B y ⊔ (S.A p y).pow _) w ρ e := fun few => by
  let := (C p).datum
  obtain ⟨-, sT, φ, -, oφ, range, eA⟩ := h
  replace range : ((Q.emb p).onMap φ).range = Q.emb p T.space := by simp [← range, Hom.map_image]
  have := on_onMap (Q.emb p) oφ; have := T.on β p
  have e y := preimage_diag ((Q.emb p).onMap φ) ((T.le β p y).trans range.ge) (o y) (by sites) (by sites)
  simp only [eA, ← e]
  exact few.preimage _ ((range_diag _).trans (congrArg _ range)).le (on_diag (away oφ S.off p))

variable [Finite ι] [Nonempty ι]

set_option maxHeartbeats 400000 in
theorem Twigs.Closed.stage (closed : X.Closed) (pw : ∀ k, 0 < w k) (θ₁ : 1 ≤ θ) (pu : 0 < u) (k : ℕ) (ε) (l : ι → ℝ) : ∀ᶠ δ₀ in 𝓝[>] 0, ∀ᶠ ξ in 𝓝[>] 0,
    ∀ {N U R D δ τ q T} {B : Family C (Fin N)}, X.Based U D δ w B τ q → δ ≤ ξ → Set.Countable R → allSites C ⊆ R → Disjoint R U → T ∈ X.frames δ₀ → Disjoint U T.sites →
      ∀ᶠ β in T.thin, ∀ {Θ e M} (S : Stem Q Θ e), S.IsRationalFormOf T β → Disjoint (R ∪ U) S.U → S.Fills B (D + 3 * ξ) θ ξ k ε w l M →
        ∃ (V : Set Site) (t a : Fin (k + 1) → _) (A : _), V.Countable ∧ Disjoint R V ∧ X.IsLine V θ u (w + fun _ => u) q t a A ∧
          ∀ p, l p ≤ (C p).span θ (fun _ => ε) (w + fun _ => ε) (A p) (ball 0) + 2 * u := by
  have w₀ : 0 ≤ w := (pw · |>.le)
  obtain ⟨v, pv, line⟩ := exists_small (eventually_all.2 fun p => (C p).eventually_line w₀ θ₁ pu k)
  obtain ⟨e, pe, line, eu⟩ := exists_small ((eventually_all.2 line).and (near_zero (f := (4 * ·)) (g := fun _ => u) (by simpa using pu)))
  filter_upwards [Ioc_mem_nhdsGT pu, eventually_all.2 fun p => near_zero (f := fun x => (C p).vol (w + fun _ => v + x) + e / 2) (g := fun _ => (C p).vol (w + fun _ => v) + e)
    (by simpa using pe)] with δ₀ ⟨pδ₀, δu⟩ vol
  filter_upwards [X.product_line_bound pw δ₀ pδ₀ v pv _ (half_pos pe), Ioo_mem_nhdsGT pu, near_zero (f := (3 * ·)) (g := fun _ => e) (by simpa using pe),
    eventually_all.2 fun p => near_zero (f := fun x => 3 * x * (Nat.card (Fin (k + 1)) * (C p).vol fun _ => ε)) (g := fun _ => u) (by simpa using pu)]
    with ξ few ⟨pξ, ξu⟩ ξe deep N U R D δ τ q T B h δξ cR sR dU mT dT
  have oB p y := (h.on p y).1; have rB p := (h.basis p δ le_rfl).reads; have lB := X.line_mono h.line δξ
  filter_upwards [eventually_all.2 fun p => few T mT B lB p U h.countable (h.off.mono_left (subset_allSites p)) dT (oB p),
    closed lB mT h.countable oB (add_le_add le_rfl fun _ => δu : _ ≤ w + fun _ => u) pξ.le ξu, (tendsto_nhdsWithin_iff.2 ⟨T.small, T.exc_eq.mono fun _ => And.left⟩).eventually
      ((near_zero (f := ((2 * N + 1) * ·)) (g := fun _ => ξ) (by simpa using pξ)).and (eventually_all.2 fun p => near_zero (f := (· * |l p|)) (g := fun _ => u) (by simpa using pu)))]
    with β few closed thin Θ _ M S of dS fills
  rw [← of.1] at thin
  have pμ := (S.balanced (Classical.arbitrary ι)).pos.1; have cS := (S.balanced (Classical.arbitrary ι)).countable; have oA p := (S.balanced p).on
  replace few p := of.product_line_bound (oB p) (dS.mono_left (by simp)) (of.1 ▸ (few p).1)
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, m * S.μ ≤ 1 ∧ 1 ≤ (m + 1) * S.μ :=
    ⟨⌊1 / S.μ⌋₊, (le_div_iff₀ pμ).1 (Nat.floor_le (by positivity)), (div_le_iff₀ pμ).1 (Nat.lt_floor_add_one _).le⟩
  obtain ⟨V, σ, cV, dV, kσ, oσ, iσ, basis⟩ := h.exists_tensor S cR sR dU dS m₁ m₂ δξ thin.1
  have dL := dU.union_right (dS.mono_left (by simp))
  obtain ⟨M, fills, oM⟩ := fills.exists_off rB oB h.countable cS cR dL
  have sM : Cover.Rational.Spanned Q.k (M.right (Fin m)) :=
    let ⟨_, _, b, h, e⟩ := fills.rational; ⟨_, inferInstance, b.right _, Class.HasMap.right h, by rw [← ball_right, act_right, e]⟩
  obtain ⟨g, -, kg, -, og, -, -, -, eg⟩ := sM.exists_basis Q.ground (Fin k) (by simp; grw [fills.rk_le]; linear_combination (k : ℝ) * m₁) cR
  obtain ⟨W, sW, cW, og⟩ := On.exists_countable og
  obtain ⟨G, cls, first, eG⟩ := exists_cons σ g
  have kG : Q.k G.graph := cls _ kσ kg
  have oG := cls (On (V ∪ W)) (On.inl oσ) (On.inr og)
  have dG := dV.union_right (Set.subset_compl_iff_disjoint_left.1 sW)
  have off := away oG (dG.mono_left sR)
  have iG p := onMap_integral (Q.scales p) (φ := G) (by grw [eG, eg, fills.le, iσ, ← h.pos, ball_right, sup_idem])
  replace iσ p : ((Q.emb p).onMap σ).act (ball 0) ≤ ball D := by simpa [mod_act] using (Q.mod p).mono iσ
  replace eG p : ((Q.emb p).onMap G).act (ball 0) = ((Q.emb p).onMap σ).act (ball 0) ⊔ (Q.mod p M).right _ := by simpa [eg, mod_act] using congr(Q.mod p $eG)
  replace first p : (Q.emb p).onMap σ = ((Q.emb p).onMap G).comp (.ofMat (axis 0)) := by simp [← first]
  have mZ : Q.Mem fun p y => (B p y ⊔ (S.A p y).pow _).right (Fin m) := .inter fun _ => Q.comap _ ((X.mem (X.line lB)).sup (S.mem.pow _))
  obtain ⟨L, t, cL, dt, ot, it, near, eq⟩ := mZ.exists_coordinates (e := e) kG kσ ((cV.union cW).union (h.countable.union cS)) cR (dG.union_right dL) (On.inl oG) (On.inl (On.inl oσ))
    (fun _ _ => On.inr (by clear * - oA oB; sites)) (fun p => (basis p e (by linarith)).inj) fun p => by
      refine ((C p).mean.mono (g := fun y => m * gens (Q.mod p M) (ball (D + 3 * ξ - ξ) ⊔ sub (B p y ⊔ (S.A p y).pow _)) +
        gens (ball (D + 2 * ξ)) (((Q.emb p).onMap σ).act (ball 0) ⊔ sub ((B p y ⊔ (S.A p y).pow _).right (Fin m)))) fun y => ?_).trans
          (by grw [Weight.map_add, Weight.const_mul, fills.inside, (basis p _ le_rfl).gens]; linear_combination ξ * m₁ + ξe)
      grw [eG, gens_sup_le, gens_of_le (by order), zero_add, Cover.Rational.gens_trans _ (ball (D + 2 * ξ)) _ _ (sup_within_iff.2 ⟨(le_sup_right.trans (eG p ▸ iG p)).within, by within⟩)]
      nth_rw 1 [← ball_right (D + 2 * ξ), Lax.map_right, ← right_sup, gens_right, Nat.card_fin, show D + 3 * ξ - ξ = D + 2 * ξ by ring]
  refine ⟨L ∪ (V ∪ W ∪ (U ∪ S.U)), t, ?_⟩
  have d := dt.union_right (dG.union_right dL)
  replace few p := letI := (C p).datum; (few p).right (Fin m)
  simp only [right_top, Nat.card_fin] at few
  choose c a line using fun p => letI := (C p).datum; line p (t := (t · p)) (first p ▸ basis p e (by linarith)) ((few p).mono (fun _ => le_rfl)
    (by have := (C p).vol_nonneg (w + fun _ => v); grw [vol, ← mul_assoc, m₁, one_mul]) (by linear_combination e / 2 * m₁ + pe.le / 2)) (iG p) (off p) (it · p) (first p ▸ eq p)
  refine ⟨fun i p => a p i, _, cL.union ((cV.union cW).union (h.countable.union cS)), d, ⟨closed S _ of (dS.mono_left (by simp)).symm m₁ (Generators.mem_preimage mZ kG) fun p => ?_,
    fun p y => ⟨On.inr (Class.HasMap.preimage (On.inl (on_onMap _ oG)) (On.inr (by clear * - oA oB; sites))), On.inr (On.inr (On.inl (h.on p y).2)), (On.inl <| ot · p y)⟩,
    (near · |>.mono eu), fun p => ⟨d.mono_left ((subset_allSites p).trans sR), _, line p⟩⟩, fun p => ?_⟩ <;> let := (C p).datum
  · have r := reads_preimage (basis p _ le_rfl).reads _ (off p); rwa [← r.value_eq] at r
  have big := Chart.le_span (θ := θ) (d := 3 * ξ) (PairedFactors.Fam.sup (.inl ⟨rB p, oB p⟩) (.inr (.pow ⟨S.reads p, oA p⟩))).reads (iG p) (by simpa using (Q.mod p).mono fills.le) (off p)
    ((Q.scales p).lies_mod.2 (Lies.mono fills.lies (Set.compl_subset_compl.2 (subset_allSites p)))) (le_sup_right.trans (eG p).ge) ((eG p).trans_le (sup_le_sup_right (iσ p) _))
    (by positivity) (le_add_of_nonneg_left w₀ : (fun _ => ε) ≤ _)
  grw [← fills.spans, deep, Nat.card_fin] at big
  have := sub_nonneg.2 m₁
  linear_combination big + thin.2 p + (1 - m * S.μ) * le_abs_self (l p) + |l p| * m₂

theorem Twigs.Filled.rows (filled : X.Filled) (closed : X.Closed) (pw : ∀ k, 0 < w k) (pγ : 0 < γ) (pδ : 0 < δ) : ∃ k, ∀ θ ≥ 1, ∀ᶠ u in 𝓝[>] 0, ∀ᶠ d in 𝓝[>] 0,
    ∀ {N U R D τ q} {B : Family C (Fin (N + 1))}, X.Based U D d (w - fun _ => u) B τ q → Set.Countable R → allSites C ⊆ R → Disjoint R U →
      ∃ (V : Set Site) (t a : Fin (k + 1) → _) (A : _), V.Countable ∧ Disjoint R V ∧ X.IsLine V θ u w q t a A ∧ ∀ p, ∀ δ' ∈ Set.Icc δ δ⁻¹, (C p).Generates θ γ δ' w (a · p) := by
  choose M wider using fun p => (C p).exists_deficit_le pw fun _ => δ⁻¹
  have pV p := (C p).vol_pos (w := 1) (by simp)
  obtain ⟨b, pb, small⟩ := exists_small (eventually_all.2 fun p => near_zero (f := fun b => M p * (3 * b)) (g := fun _ => (C p).vol 1 * γ) (by simpa using mul_pos (pV p) pγ))
  obtain ⟨ε, pε, ⟨k, filled⟩, εδ, vol⟩ := exists_small ((filled w pw b pb).and ((near_zero (f := id) (g := fun _ => δ) pδ).and
    (eventually_all.2 fun p => near_zero (f := fun x => (C p).vol (w + fun _ => x)) (g := fun _ => (C p).vol w + b) (by simpa [← Pi.zero_def] using pb))))
  refine ⟨k, fun θ θ₁ => ?_⟩
  have pθ := one_pos.trans_le θ₁
  filter_upwards [nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun u : ℝ => w - fun _ => u) (by fun_prop) 0 w (sub_zero w)).eventually filled), Ioc_mem_nhdsGT pε,
    eventually_all.2 (Ioo_mem_nhdsGT <| pw ·), eventually_all.2 fun p => near_zero (g := fun _ => θ * (3 * b))
      (f := fun u => (C p).vol ((w - fun _ => u) + fun _ => ε) * (θ + ((θ + 2) * u + u + (k + 1 : ℕ) * u)) - θ * ((C p).vol (w - fun _ => u) - b) + 2 * u +
        θ * (k + 1 : ℕ) * ((C p).vol (fun _ => ε) - (C p).vol fun _ => ε - u)) (by simp [← Pi.zero_def]; nlinarith [vol p])] with u filled ⟨pu, uε⟩ uw error
  obtain ⟨δ₀, pδ₀, filled, stage⟩ := exists_small (filled.and
    (closed.stage (w := w - fun _ => u) (fun k => sub_pos.2 (uw k).2) θ₁ pu k ε fun p => θ * ((C p).vol (w - fun _ => u) - b)))
  obtain ⟨ξ, pξ, stage⟩ := exists_small stage
  filter_upwards [filled ξ pξ θ θ₁, Ioc_mem_nhdsGT pξ] with d filled dξ N U R D τ q B h cR sR dU
  have cU := h.countable.union (cR.mono (Set.sdiff_subset (t := allSites C)))
  obtain ⟨T, mT, dT⟩ := X.exists_frame cU δ₀ pδ₀
  obtain ⟨β, ⟨_, S, of, dS, _, fills⟩, stage⟩ := ((filled N _ B (D + 3 * ξ) (by linarith [h.pos]) cU (h.off.union_right Set.disjoint_sdiff_right) (fun p y => On.inl (h.on p y).1) h.line
    (h.window θ θ₁ _ (by linarith)) T mT dT).and_eventually (stage h dξ.2 cR sR dU mT (dT.mono_left (by simp)))).exists
  obtain ⟨V, t, a, A, cV, dV, line, big⟩ := stage S of ((S.off.union_left dS.symm).mono_left (by clear * -; tauto_set)) fills
  rw [sub_add_cancel] at line
  refine ⟨V, t, a, A, cV, dV, line, fun p x m => ?_⟩
  obtain ⟨off, c, row⟩ := line.2.2.2 p
  have a₁ := row.span_le (X.reads p (X.line line.1) cV off (line.2.1 p · |>.1)) pθ pu.le (uw · |>.2.le) fun _ => ε - u
  have a₂ := wider p (x := fun _ => ε - u) (z := fun _ => x) row.form pθ.le (fun _ => sub_nonneg.2 uε) (fun _ => (sub_le_self ε pu.le).trans (εδ.trans m.1)) fun _ => m.2
  rw [show (fun _ => ε - u) + w = (w - fun _ => u) + fun _ => ε by ext; simp; ring] at a₁ a₂
  rw [show ((fun _ => ε - u) + fun _ => u) = fun _ : Fin 2 => ε by ext; simp] at a₁
  replace a₂ := a₂.trans (mul_le_mul_of_nonneg_left (le_trans (by linarith [big p]) (error p)) (Nat.cast_nonneg _))
  have := pV p
  rw [Chart.Generates, (C p).image_eq _ (add_comm ..), add_comm w]; field_simp; linear_combination a₂ + θ * small p

theorem Twigs.Filled.pure (filled : X.Filled) (closed : X.Closed) (flats : X.Flats) : X.Pure := fun w pw => by
  choose! k rows using fun γ δ (h : 0 < γ ∧ 0 < δ) => filled.rows closed pw h.1 h.2
  refine ⟨k, fun θ θ₁ η pη s S cS => ?_⟩
  obtain ⟨u, pu, rows, uη, uw⟩ := exists_small ((eventually_all.2 fun x : {x : s // 0 < x.1.1 ∧ 0 < x.1.2} => rows _ _ x.2 θ θ₁).and
    ((near_zero (f := id) (g := fun _ => η) pη).and (eventually_all.2 (Ioo_mem_nhdsGT <| pw ·))))
  obtain ⟨d, pd, rows⟩ := exists_small (eventually_all.2 rows)
  have cR := (countable_allSites (C := C)).union cS
  obtain ⟨N, U, D, B, τ, q, dU, h⟩ := flats.exists_based (w := w - fun _ => u) (fun k => sub_pos.2 (uw k).2) pd cR (by simp)
  choose V t a A cV dV line gen using fun x => rows x h cR (by simp) dU
  obtain ⟨off, dS⟩ := Set.disjoint_union_left.1 (Set.disjoint_iUnion_right.2 dV)
  refine ⟨_, q, Set.countable_iUnion cV, dS, fun γ pγ δ pδ m => ?_⟩
  have line := (line ⟨⟨_, m⟩, pγ, pδ⟩).mono uη off
  exact ⟨_, _, _, Set.union_eq_right.2 (Set.subset_iUnion V _) ▸ line, gen ⟨⟨_, m⟩, pγ, pδ⟩⟩

theorem Twigs.of_pure {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var} {Z : ∀ p, (C p).Twinned} (h : Q.Carries v Z)
    (flats : (of h).Flats) (broad : ∀ p, letI := (C p).datum; Folding.Broad (Z p).X (C p).scales)
    (sep : ∀ p {a : Type} [Finite a] {B : Family C a}, Q.Mem B → letI := (C p).datum; (Z p).X.Tells (B p)) : (of h).Pure :=
  ((of h).lifts Z (fun p => letI := (C p).datum; (broad p).wide) id (fun l p => (l.2 p).2) sep).filled.pure (of_closed h) flats

end SteinbergForms.Canonical
