import Gln.GaussianModel.SteinbergForms.FilledFibre.BumpFunctions.Cutoff

noncomputable section
namespace SteinbergForms.Leaf.Bumps
open GaussianFoundations Maass RankTwoForms Filter Set Topology MeasureTheory MulOpposite Setting Filling.Limit
open Filling (Divisor Wall)
open Filling.Stage (Back)
open Filling.Cells (apart)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power deep_zero_iff)
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {f : Pt (m + 1) → Cl} {D : Divisor (m + 1)} {k c η : ℝ} {P : Outline} {Z : Set G} {y : Roots Cl}

theorem exists_enlarge {b : Back L} {s : Spec m P} {d q Q T Z e A B g} (t : DiscFractionData b s d q Q T Z e) (h : Filling.Stage.Swap A B g) (o : Disjoint (T ∪ Z) (A ∪ B)) :
    ∃ u : DiscFractionData b s d q Q (T ∪ A) (Z ∪ B) e, u.fractionData.narrow = t.fractionData.narrow := by
  let κ := t.fractionData.fractionConstruction
  obtain ⟨c₁, c₂, d₁, i₁, m₁, f₁, s₁⟩ := κ.toSwap; obtain ⟨c₃, c₄, d₂, i₂, m₂, f₂, -⟩ := h
  rw [Set.disjoint_left] at o d₁ d₂
  have a : ∀ s ∈ T ∪ Z, g s = s := fun s m => f₂ s (o m <| .inl ·) fun k => o m (.inr (i₂ s ▸ m₂ _ k))
  have a' : ∀ s ∈ A ∪ B, t.swap s = s := fun s m => f₁ s (fun k => o (.inl k) m) fun k => o (.inr (i₁ s ▸ m₁ _ k)) m
  have eq {x : Bop K} (h : x.On T) : (t.swap * g) • x = t.swap • x := by rw [mul_smul, h.fixed fun s m => a s (.inl m)]
  have sub := κ.subset
  refine ⟨{ t with swap := t.swap * g, fractionData := { t.fractionData with
    subset := t.fractionData.subset.imp_right le_sup_of_le_left, cut := t.fractionData.cut.imp_right (·.mono (by gcongr; simp)), on_narrow := t.fractionData.on_narrow.mono (by grind)
    fractionConstruction := ⟨⟨c₁.union c₃, c₂.union c₄, ?_, ?_, ?_, ?_, s₁.mono fun s m => ⟨.inl m.1, by simp [a s (.inr m.1), m.2]⟩⟩, κ.sites ∪ B, by gcongr, ?_, κ.unit, κ.cut,
      fun x => (κ.on_jets x).mono (by simp), fun x => (κ.on_frame x).mono (by simp), κ.rank_jets, κ.rank_unit, ?_, κ.proj_cut,
      κ.on_cut.mono fun s m => ⟨.inl m.1, not_or_intro m.2 (o (.inr m.1) <| .inr ·)⟩, κ.size, κ.size_mul, κ.copies,
      fun j => (κ.on_copies j).imp (·.mono (by simp)) (·.mono (by simp))⟩ } }, rfl⟩
  iterate 4 simp only [Equiv.Perm.mul_apply, Set.disjoint_left]; clear * - o d₁ d₂ i₁ i₂ m₁ m₂ f₁ f₂ a a'; grind
  · rintro s (m | m); exacts [.inl (by simpa [a s (.inl m)] using κ.mem s m), .inr (by simpa [a' _ (.inr (m₂ s m))] using m₂ s m)]
  · simpa only [one_smul, fun x => eq (κ.on_jets x), fun x => eq (κ.on_frame x)] using κ.plain.perm (T := κ.sites ∪ B) 1 (by simp)

variable (two : 2 ≤ m) (h : Filling.IsBump (L.toG.prod L.toSL).range y (k • D) (k * c) Z f) (centre : P.area.centre = Roots.up y) (k0 : 0 < k) (c0 : 0 < c)
  (nef : 0 ≤ Divisor.deg D) (opn : IsOpen Z) (cpt : IsCompact (closure Z))

include nef in
theorem ample_add_smul_coordWallDivisor (p : 0 < η) : Divisor.Ample (D + η • coordinateWallSum m) := fun k => by
  have : 0 < Divisor.deg (coordinateWallSum m) k := by simp [coordinateWallSum, Fintype.sum_prod_type_right, Divisor.deg, Wall.coord, -Fin.sum_univ_two]; positivity
  simpa using add_pos_of_nonneg_of_pos (nef k) (mul_pos p this)

include two h centre k0 c0 nef opn cpt

theorem exists_section (η0 : 0 < η) (Q : ℕ) : ∃ F, IsFn F ∧ Bounded F.support ∧ (∃ V ⊇ F.support, Special V ∧ Patched V (fun z => pw (c - ordAt z D) ^ k) F) ∧
    ∀ᶠ q in atTop, (∀ z ∈ P.zone (wallsOf D) Q, z.base ∈ P.disc q → ∀ γ : SL(m + 1, ℚ_[ℓ]), F (γ • z) = f (γ • z)) ∧ ∀ᶠ Q in atTop,
      ∀ {R T : Set Site} {e : Bop K} {ψ : L.Fun} {t ε}, t ∈ Ioo 0 η → P.Nice q Q (wallsOf D) (.std _ fun _ => t) 0 e ψ → ψ.On R → L.sites ⊆ R → R ⊆ T → T.Countable →
        (T \ R).Infinite → IsProj e → e.On (T \ L.sites) → 0 < ε → ∃ (S : L.Fun) (p : Bop K) (w : ℝ), Deep 0 p ∧ (1 - p).rank ≤ ε ∧ S.On T ∧
          P.Sharp (1, 0) q Q (wallsOf D) (D + (2 * η) • coordinateWallSum m) (-(2 * η)) e S ∧
          Lifts L F k Z (P.zone (wallsOf D) Q) (weight q P (η • coordinateWallSum m) (-η) 1) (weight q P (D + (2 * η) • coordinateWallSum m) (c - η) w) (op p • ψ) S := by
  classical
  obtain ⟨F, V, X, fn, supp, sV, patch, zone, cut⟩ := exists_cut h centre k0 c0 η0 Q
  have bd := h.bounded.subset (supp.1.trans inter_subset_left)
  obtain ⟨R, R1, lifts⟩ := exists_lifts L (by omega) fn k0 bd opn cpt fun γ g a z x b y => L.injective <| by
    simpa using congr($(h.disjoint _ ⟨γ, rfl⟩ g (subset_closure a) z (supp.1 x).1 (subset_closure b) (supp.1 y).1).1)
  have poles : (D + (2 * η) • coordinateWallSum m).support ⊆ wallsOf D :=
    Finsupp.support_add.trans (Finset.union_subset (support_subset D) (Finsupp.support_smul.trans (support_coordWallDivisor_subset D)))
  obtain ⟨supp, le, r, r0, inner⟩ := supp
  obtain ⟨⟨τ, low⟩, _, C, -, top⟩ := And.intro (exists_le_ordAt P _ poles r0) fn
  obtain ⟨t, eC⟩ := Curve.exists_eq_negPower (show 0 < C ^ k⁻¹ + 1 by positivity)
  refine ⟨F, fn, bd, ⟨V, supp.trans inter_subset_right, sV, patch⟩, cut.mono fun q ⟨w, w1, rise, eq, cut⟩ => ⟨eq, ?_⟩⟩
  filter_upwards [zone R R1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (c - τ - t)] with Q zone big R T e ψ d ε hd nice on sR RT cT room pe oe ε0
  have p : (0 : ℝ≥0) < 1 / (Q + 1) := by positivity
  obtain ⟨x, S, hx, sec, H⟩ := lifts (T := op (power K η)⁻¹.1 • ψ) (θ := Q - η) (half_pos p) (half_lt_self p) one_pos (hasPoles poles).sides
    (isPeriod_weight poles (fun k => (ample_add_smul_coordWallDivisor nef (by positivity) k).le) (by linarith) (half_pos p))
    (let ⟨τ, l⟩ := exists_le_ordAt P _ poles (half_pos p)
     ⟨_, negPower_pos (c - τ), fun z m => negPower_anti (by linarith [l z m, mul_nonneg (zero_le_one.trans w1) (P.rise_nonneg q z)])⟩) cut (P.inner _ Q).1 (sep_subset ..) zone
    (by simpa using (nice.smul (.power_inv η)).isSection)
    (le_smul nice.le (.power_inv η) fun z m => by rw [map_smul, smul_eq_mul]; linarith [ordAt_std_le_mul_coordWallDivisor (log_ne m.1.1) hd])
    (fun y z m => root_le (t := t) k0 ((top y).trans ((NNReal.rpow_inv_le_iff k0).1 (eC ▸ le_self_add)))
      (by linarith [low z (inner m), mul_nonneg (zero_le_one.trans w1) (P.rise_nonneg q z)])) Q _ (mul_pos η0 ε0)
  obtain ⟨x', p, ix, ip, idem, rk, mul⟩ := hx.exists_proj η0
  obtain ⟨A, cA, oA⟩ := (op x' • S).exists_on
  obtain ⟨g, fix, into⟩ := Filling.Cells.exists_perm_into cA RT cT room
  have fx (s) (m : s ∈ L.sites) := fix s (sR m)
  have off := oe.mono (sdiff_subset_compl ..)
  replace H := ((H.map (T' := op p • ψ) (DistribSMul.toAddMonoidHom _ (op x')) (·.integral ix) fun _ => by
    simp [smul_smul, ← op_mul, mul_assoc, mul]).map (T' := op (g • p) • ψ) (L.copy g fx).map.toAddMonoidHom (le_copy fx).2 fun γ => by
      simp [Transport.smul, ((fn.pull γ).on k0 on).copy_eq fx fix]).map (T' := op (g • p) • ψ) (L.left e).toAddMonoidHom
        (fun l => (l.left off).mono inter_subset_left le_rfl fun _ _ => mul_le_of_le_one_left' (deep_zero_iff.1 pe.deep)) fun γ => by
          simp [(fn.pull γ).left k0 off, nice.cut]
  refine ⟨L.left e ((L.copy g fx).map (op x' • S)), g • p, w, by simpa, ?_, ((((L.copy g fx).on_iff).2 oA).mono (into.trans (by simp))).left off (oe.mono sdiff_subset),
    ⟨by rw [← Module.End.mul_apply, ← L.left_mul off off, pe.idem], (((isSection_copy fx).2 (sec.smul (θ' := Q) (by simpa))).left (θ' := Q) off
      (by simpa using deep_iff_nnnorm_le_power.1 pe.deep)).mono le_rfl (by linarith), ?_⟩, H⟩
  · rw [Bop.rank_one_sub (by rw [← smul_mul', idem]), Bop.rank_perm]; linarith
  refine H.le le_rfl (fun z m => negPower_anti ?_) fun γ _ _ _ z m => root_le k0 (le _) ?_ <;> have n := log_ne m.1.1 <;> rw [P.weight_gauss n]
  · have := negPower_le_negPower.1 ((P.size_eq q z).ge.trans (max_le (P.mem_set.1 m.1.1) (negPower_anti (by linarith [P.depth_circle_eq_add q, q.cast_nonneg (α := ℝ)]))))
    rw [P.depth_circle_eq_add] at this; linarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 w1)]
  · simp only [ordAt_move n, map_add, map_smul, smul_eq_mul]; linarith [mul_nonneg η0.le (ordAt_coordWallDivisor_nonneg n)]

variable (L f D k c Z) in
structure Serves (U : Set G) (δ ε : ℝ) (x : G × Pt (m + 1)) (a : Bop K) : Prop where
  deep {t} : t ≤ c → (∀ γ, ∀ u ∈ U, L.toG γ * x.1 * u ∈ Z → ‖f (L.toSL γ • x.2)‖₊ ≤ pw (t - ordAt x.2 D) ^ k) →
    Deep (t - ordAt x.2 D - δ * (ordAt x.2 (coordinateWallSum m) + 2)) a
  count {t} (γ) : t + δ * (ordAt x.2 (coordinateWallSum m) + 4) ≤ c → (∀ u ∈ U, L.toG γ * x.1 * u ∈ Z) → pw (t - ordAt x.2 D) ^ k ≤ ‖f (L.toSL γ • x.2)‖₊ →
    1 - 4 * ε ≤ a.count (t - ordAt x.2 D + 3 * δ)

theorem eventually_bump (b : Back L) (s : Spec m P) (hs : s.walls = wallsOf D) {U : Set G} (u : U ∈ 𝓝 1) : ∀ᶠ d in s.designs G, ∀ᶠ q in atTop, ∀ᶠ Q in atTop,
    ∀ {R T S e} (t : DiscFractionData b s d q Q T S e), t.fractionData.narrow.On R → L.sites ⊆ R → R ⊆ T → (T \ R).Infinite → ∃ (φ : L.Fun) (v : Bop K),
      P.Sharp (1, 0) q Q s.walls (D + (2 * P.slack) • coordinateWallSum m) 0 e φ ∧ φ.On T ∧ v.On S ∧ Deep 0 v ∧
        ∀ x, x.2 ∈ s.set q → Serves L f D k c Z U s.loss s.err x (t.fractionData.frac v x φ) := by
  have η0 := P.slack_pos; have loss := s.le_loss
  obtain ⟨F, fn, bd, ⟨V, supp, sV, patch⟩, sec⟩ := exists_section two h centre k0 c0 nef opn cpt η0 s.size
  have slow {E : Divisor _} (h : E.support ⊆ wallsOf D) := P.slow_ordAt (hasPoles (h.trans hs.ge))
  obtain ⟨Q₁, ballD⟩ := s.eventually_ball b (slow (support_subset D)) (fun _ o γ => by rw [ordAt_move o]) η0
  obtain ⟨_, ballE⟩ := s.eventually_ball b (slow (support_coordWallDivisor_subset D)) (fun _ o γ => by rw [ordAt_move o]) one_pos
  obtain ⟨H, high⟩ := (Outline.eventually_le (slow (support_subset D) Q₁)).exists
  obtain ⟨C, cC, mC⟩ := (P.inner s.walls Q₁).1.exists_isCompact bd
  obtain ⟨r, const, r0⟩ := ((patch.eventually_ball sV bd supp (NNReal.rpow_pos (p := k) (negPower_pos (c + H)))).and self_mem_nhdsWithin).exists
  obtain ⟨B, wider⟩ := P.exists_wider (L := L) η0
  obtain ⟨H', tame⟩ := (s.exists_tame b (hasPoles_std fun _ => P.slack) B).exists
  filter_upwards [s.of_radius (ballD.and (ballE.and (Filling.Stage.Making.moves_near cC r0))), s.of_width (Ioo_mem_nhdsGT η0), tame, s.eventually_depth (H' + 2 * s.loss),
    s.eventually_small u one_pos, s.eventually_designs (p := fun A _ _ _ => 3 * A.loss ≤ s.loss) (.of_forall fun _ => .of_forall fun _ => ⟨_, univ_mem, fun _ _ e _ _ _ =>
      .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => by nlinarith [s.err_le]⟩)] with d ⟨ballD, ballE, mov⟩ width tame depth ⟨small, _⟩ fine
  filter_upwards [sec] with q ⟨eq, sec⟩
  filter_upwards [sec, tame, eventually_ge_atTop Q₁] with Q sec tame big R T _ e t on sR RT room
  rw [← hs] at sec eq
  have e0 : 0 < e.rank * t.fractionData.rank := (mul_nonneg e.rank_nonneg t.fractionData.rank_pos.le).lt_of_ne' fun z => by simpa [z] using t.fractionData.fractionConstruction.size_mul
  obtain ⟨S, p, w, dp, rp, oS, sharp, lifts⟩ := sec width t.narrow on sR RT t.fractionData.fractionConstruction.left room t.fractionData.cut.1
    (t.fractionData.cut.2.mono (sdiff_subset_sdiff_right t.fractionData.subset.1)) (mul_pos s.err_pos e0)
  have dv := t.fractionData.fractionConstruction.small.deep_gen
  refine ⟨op (power K (2 * P.slack)).1 • S, _, ⟨by simp [sharp.cut], sharp.isSection.smul (deep_iff_nnnorm_le_power.1 (Deep.power _).mono), le_smul sharp.le (.power _) fun _ _ => by linarith⟩,
    oS.smul (Bop.on_power ..), t.fractionData.fractionConstruction.small.on_gen, dv, fun x hx => ?_⟩
  rw [← oS.left_eq (Bop.on_power ..), ← t.fractionData.mul_frac (Bop.on_power ..)]
  replace ballD := ballD q _ hx _ (b.mem_moves x.1); replace ballE := ballE q _ hx _ (b.mem_moves x.1)
  have n := log_ne hx.1.1.1
  have near {z} (i : z ∈ P.zone s.walls Q₁) {γ : SL(m + 1, ℚ_[ℓ])} (l : pw (c - ordAt z D) ^ k < ‖F (γ • z)‖₊) :=
    And.intro (mov γ (mC γ z i (nnnorm_pos.1 l.pos)) z) <| const (γ • z) (by rwa [ordAt_move (log_ne i.1.1)])
      (l.le.trans' (by gcongr; linarith [(abs_le.1 (high z i)).1]))
  have disc {z} (i : z ∈ d.plan.ball (b.rep x).2 t.discs.outer) : P.rise q z = 0 := P.rise_eq ((t.ball_eq (z := (b.rep x).2) (base_move _ x.2 ▸ hx.2)).le i).2
  have sub : d.plan.ball (b.rep x).2 t.discs.outer ⊆ P.zone s.walls Q := fun z i => Outline.zone_mono big (ballD z i.1).1
  have E0 := ordAt_coordWallDivisor_nonneg n; have E1 := mul_le_mul_of_nonneg_right loss E0; have E2 := mul_nonneg η0.le E0
  have err {τ} (l : τ ≤ c - ordAt x.2 D - s.loss * (ordAt x.2 (coordinateWallSum m) + 1)) (z) (i : z ∈ d.plan.ball (b.rep x).2 t.discs.outer) :
      weight q P (D + (2 * P.slack) • coordinateWallSum m) (c - P.slack) w z ≤ pw τ := negPower_anti <| by
    simp only [disc i, map_add, map_smul, smul_eq_mul]; linarith [(ballD z i.1).2, mul_le_mul_of_nonneg_left (ballE z i.1).2 η0.le]
  refine ⟨fun {τ} l H => (Deep.power _).mul (t.fractionData.deep_frac (t := τ - ordAt x.2 D - s.loss * (ordAt x.2 (coordinateWallSum m) + 1)) dv fun _ =>
    lifts.le sub (err (by linarith)) fun γ g ⟨u, i, e⟩ a z j => root_le (t := τ - P.slack - ordAt x.2 D) k0 (not_lt.1 fun o => ?_) ?_), fun {τ} γ l a o => ?_⟩
  · obtain ⟨mv, -, same⟩ := near (ballD z j.1).1 (o.trans_le' (by gcongr 2; linarith [(ballD z j.1).2]))
    have := H (γ * b.elem x.1) u (small i) (by simpa [← e, Back.rep, mul_assoc] using a)
    rw [← eq _ hx.1 hx.2, map_mul, mul_smul] at this
    exact o.not_ge ((same _ (mv _ ((Filling.Cells.apart_comm ..).trans_le j.1))).ge.trans (this.trans (by gcongr; linarith)))
  · simp only [disc j, map_smul, smul_eq_mul]; linarith [mul_le_mul_of_nonneg_left (ballE z j.1).2 η0.le]
  rw [← eq _ hx.1 hx.2, show L.toSL γ • x.2 = L.toSL (γ * (b.elem x.1)⁻¹) • (b.rep x).2 by simp [Back.rep, mul_smul]] at o
  obtain ⟨mv, an, same⟩ := near (ballD (b.rep x).2 (by simpa [apart, Back.rep] using d.plan.radius_pos.le)).1
    (o.trans_lt' (NNReal.rpow_lt_rpow (powNeg_lt_powNeg_iff.2 (by rw [Back.rep, ordAt_move n]; linarith)) k0))
  obtain ⟨v, hv⟩ := Curve.exists_eq_negPower (NNReal.rpow_pos (p := k⁻¹) ((NNReal.rpow_pos (negPower_pos _)).trans_le o))
  rw [NNReal.rpow_inv_eq_iff k0.ne'] at hv; rw [hv, NNReal.rpow_le_rpow_iff k0, negPower_le_negPower] at o
  have := (fn.pull _).le_count (θ := 2 * s.loss) k0 t.fractionData hx (analytic_pull _ (fun z i => mv z i.1) an) (fun z i => (same _ (mv z i.1)).trans hv)
    ((tame t (wider _ ⟨width.1, width.2.le⟩ t.narrow)).tamed _ (b.rep_mem hx)) (oS.mono (t.fractionData.fractionConstruction.disjoint.subset_compl_right.trans (by simp))) sharp.cut dp rp
    (map_smul (L.root _ k) (op p) _ ▸ (lifts.near (A := (b.rep x).1 • d.plan.leaves.supp) _ sub (fun g ⟨u, i, e⟩ => by simpa [← e, Back.rep, mul_assoc] using a u (small i))
      fun z i => nnnorm_pos.1 (((same _ (mv z i.1)).trans hv).symm ▸ NNReal.rpow_pos (negPower_pos _))).mono inter_subset_left le_rfl (err (by linarith)))
    ⟨by linarith, by linarith⟩
  rw [← Units.inv_mul_cancel_left (power K (2 * P.slack)) (t.fractionData.frac _ x S)] at this
  exact this.trans ((Deep.power_inv _).count_mul_left _)

end SteinbergForms.Leaf.Bumps
