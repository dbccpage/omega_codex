import Gln.GaussianModel.SteinbergForms.Descent.Transport.StabilityConditions
import Gln.GaussianModel.SteinbergForms.Descent.Transport.FinitelyManyFormulas

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Filter Transport

variable {k K F Ω : Lin} [Tensor k] [Tensor K] [Tensor F] {I J : Type} [DecidableEq I] [Fintype I] [Preorder J] [Fintype J]

structure CoinSiteAssignment.Reads (C : CoinSiteAssignment k I) (R : Set Site) {B : FreeIntComplex} (ω : Oper k B (Finset I) J) (φ : Formula K J) : Prop where
  oper (j S) : On (R ∪ ⋃ l ∉ S, C.sites l) ((ω.sub j).map (keep (ω.corner · j = S)))
  formula (j a) : On (R ∪ ⋃ l ∉ ω.corner a j, C.sites l) (φ.src j)
  indep (j) : ∃ U, On U (φ.src j) ∧ On Uᶜ (ω.sub j)

namespace Transport

theorem off_free {C : CoinSiteAssignment K I} {R S} {ι : Type} [Finite ι] {X : K.Sub ι} (x : C.within (On Rᶜ) S X) : On (R ∪ ⋃ l ∉ S, C.sites l)ᶜ X := by
  simpa only [Set.compl_union, Set.compl_iUnion, Set.iInter_subtype] using On.inter x.2 (On.iInter fun l : {l // l ∉ S} => (C.cls_iff.1 x.1 l).2 l.2)

omit [Fintype J] in
theorem abs_euler_le {V : Cx K J} {G : Cx F J} {c η j} (h : ∀ n, c * (G.below n j - η) ≤ V.below n j) : |V.euler j - c * G.euler j| ≤ c * η := by
  obtain ⟨n, k⟩ := eventually_atTop.1 ((V.eventually_below_eq j).and (G.eventually_below_eq j))
  have a := h (2 * |n|); have b := h (2 * |n| + 1)
  have l : n ≤ 2 * |n| := by linarith [le_abs_self n, abs_nonneg n]
  simp only [k _ l, k _ (l.trans (le_add_of_nonneg_right zero_le_one)), (even_two_mul _).neg_one_zpow, (odd_two_mul_add_one _).neg_one_zpow] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem rank_defect_le_cohomology {V : Cx K J} {G : Cx F J} {g : J → ℝ} {c η r D a x y x' y' ε : ℝ} (c0 : 0 < c) (pos : 0 ≤ η) (r0 : 0 < r) (ha : a ∈ Set.Icc 0 D)
    (hg : ∀ j, g j ∈ Set.Icc 0 (D * r)) (h : ∀ n j, c * (G.below n j - η) ≤ V.below n j)
    (p : c * (∑ j, (a * r * G.below 0 j + g j * G.below 1 j) - y - η) ≤ ∑ j, (a * r * V.below 0 j + g j * V.below 1 j) - x)
    (u : |x - x' * r| ≤ ε / 2 * r * ∑ j, V.h 0 j) (v : |y - y' * r| ≤ ε / 2 * r * ∑ j, G.h 0 j) :
    x' ≤ c * (y' + (r⁻¹ + 2 * Fintype.card J * D) * η) + ∑ j, ((D + ε / 2) * V.h 0 j - (D + ε / 2 - ε) * c * G.h 0 j) := by
  have := sum_le_sum (s := univ) fun j _ => show a * r * V.below 0 j + g j * V.below 1 j ≤
      c * (a * r * G.below 0 j + g j * G.below 1 j) + D * r * (V.h 0 j - c * G.h 0 j + 2 * c * η) by
    have := sub_nonneg.2 ha.2; have := sub_nonneg.2 (hg j).2
    have p := V.below_succ 0 j; have q := G.below_succ 0 j
    rw [zero_add] at p q; linear_combination (D - a) * r * h 0 j + (D * r - g j) * h 1 j + D * r * (p - c * q) + c * η * (r * ha.1 + (hg j).1)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at this p ⊢
  exact le_of_mul_le_mul_right (by linear_combination this + p + neg_le_of_abs_le u + c * le_of_abs_le v - c * η * inv_mul_cancel₀ r0.ne') r0

variable {C : CoinSiteAssignment k I} {R S P : Set Site} {O : FreeIntComplex} {ω : Oper k O (Finset I) J} {φ : Formula K J}

omit [DecidableEq I] [Fintype I] in
theorem free_subset (S : Finset I) : R ∪ ⋃ l ∉ S, C.sites l ⊆ C.all ∪ R :=
  Set.union_subset Set.subset_union_right (Set.iUnion₂_subset fun j _ _ h => .inl (C.subset_all j (.inl h)))

theorem on_of_reads (h : C.Reads R ω φ) (j) : On (C.all ∪ R) (ω.sub j) := by
  convert (On _).finsetSup (s := univ) fun S _ => On.mono (h.oper j S) (free_subset S)
  refine le_antisymm (fun x m => ?_) (Finset.sup_le fun S _ => map_le_iff.2 fun x m => by simpa using ω.graded (fun _ T => if T = S then 1 else 0) m)
  rw [show x = ∑ S, (keep (ω.corner · j = S)).app x by ext; simp]
  exact sum_mem fun S u => le_sup (f := fun S => (ω.sub j).map (keep (ω.corner · j = S))) u ⟨x, m, rfl⟩

variable [Complete k] [IsRich k] [Complete K] [IsRich K] [Complete F] [IsRich F]

theorem exists_degeneration {i : SitedFieldEmbedding k K} {e : SitedFieldEmbedding K F} {B B' w M} (m : Mixing i e B S P) (s : Weight.IsStable w) (cuts : w.HasCuts) (r : R.Countable) (room : R.Infinite)
    (dR : Disjoint R C.all) (dP : Disjoint P (C.all ∪ R)) (cP : P.Countable) (cS : S.Countable) (o : On S B) (dS : Disjoint S (C.all ∪ R)) (d : Disjoint P S)
    (sp : Splitter (fun j => (C.map i).within (On Rᶜ) j ⊓ On Sᶜ) B B' (avoiding (C.map i) w r))
    (size : ∀ E : Cx K (Finset I), E.In (C.map i).cls → ∀ S, E.size S ≤ M * (C.map i).mass w E) {G : Cx F (Finset I)}
    (g : G.In ((C.map (e.comp i)).within (C.tame (e.comp i) P ⊓ On (R ∪ S)ᶜ))) {α : Type} [Finite α] {O : α → FreeIntComplex} {κ : α → Type} [∀ a, Finite (κ a)]
    (ω : ∀ a, Oper k (O a) (Finset I) J) {Γ : ∀ a, J → k.Sub (J × κ a)} (support : ∀ a, Supported (Γ a)) (oω : ∀ a j, On Pᶜ ((ω a).sub j))
    (oΓ : ∀ a, (O a).κ → ∀ j, On Pᶜ (Γ a j)) (avoid : ∀ a j S, On (R ∪ ⋃ l ∉ S, C.sites l) (((ω a).sub j).map (keep ((ω a).corner · j = S))))
    (off : ∀ a (E : Cx K _), (E.In fun j => (C.map i).within (On Rᶜ) j ⊓ On Sᶜ) → (((ω a).map i.toHom).act E).In fun j => Apart (i (Γ a j))) {η} (pos : 0 < η) :
    ∃ (V : Cx K (Finset I)) (c : ℝ), 0 < c ∧ (V.In fun j => (C.map i).within (On Rᶜ) j ⊓ On Sᶜ) ∧
      (C.map i).tails w 0 V ≤ c * ((C.map (e.comp i)).tails w 0 G + η) ∧ (∀ S n, c * (G.below n S - η) ≤ V.below n S) ∧
      (∀ a n j, c * ((((ω a).map (e.comp i).toHom).act G).below n j - η) ≤ (((ω a).map i.toHom).act V).below n j) ∧
      ∀ a, c * (formulaTestValue ((ω a).map (e.comp i).toHom) (((support a).map i).map e) 0 (ofCut G (e B)) - η) ≤
        formulaTestValue ((ω a).map i.toHom) ((support a).map i) 0 (ofCut V B) := by
  have p (j) : Movable ((C.map (e.comp i)).sites j) (C.tame (e.comp i) P ⊓ On (R ∪ S)ᶜ) :=
    (C.movable_tame cP (dP.mono_right Set.subset_union_left) j).inf (.off (r.union cS))
  obtain ⟨_, suits⟩ := suits m C s r room dR dP cuts cP cS o dS d sp p
  replace size (E : Cx K _) (h : E.In ((C.map i).within (On Rᶜ))) (S) : E.size S ≤ |M| * (avoiding (C.map i) w r).mass (cl _ E) :=
    (size E (h.mono fun _ => inf_le_left) S).trans (CoinSiteAssignment.conditions_mass _ _ s h ▸ mul_le_mul_of_nonneg_right (le_abs_self M) ((avoiding _ w r).mass_nonneg _))
  replace avoid (a j S) : (C.map i).within (On Rᶜ) S ≤ Apart ((i ((ω a).sub j)).map (keep ((ω a).corner · j = S))) := fun _ _ _ x =>
    (On.indep_compl (by rw [← Hom.map_map]; exact i.on (avoid a j S)) (off_free x)).symm
  have this (t : Finset I ⊕ α × J ⊕ α) : ∃ ρ ν D, IsTruncatedEulerChar (fun j => (C.map i).within (On Rᶜ) j ⊓ On Sᶜ) (avoiding (C.map i) w r) ρ D ∧ m.Sees ρ ν ∧
      ∀ V n, (ρ n (ofCut V B), ν n (ofCut G (e B))) = match t with
        | .inl S => (V.below n S, G.below n S)
        | .inr (.inl (a, j)) => ((((ω a).map i.toHom).act V).below n j, (((ω a).map (e.comp i).toHom).act G).below n j)
        | .inr (.inr a) => (formulaTestValue ((ω a).map i.toHom) ((support a).map i) n (ofCut V B),
          formulaTestValue ((ω a).map (e.comp i).toHom) (((support a).map i).map e) n (ofCut G (e B))) := by
    obtain S | ⟨a, j⟩ | a := t
    · exact ⟨_, _, _, isTestValue_below sp.le (abs_nonneg M) size S, m.sees_face S, fun _ _ => rfl⟩
    · obtain ⟨D, h⟩ := exists_isTestValue_act ((ω a).map i.toHom) sp.le (abs_nonneg M) size (avoid a) j
      exact ⟨_, _, D, h, m.sees_act _ (oω a) j, fun _ _ => rfl⟩
    · obtain ⟨D, h⟩ := exists_isTestValue_formula ((ω a).map i.toHom) sp.le (abs_nonneg M) size (avoid a) ((support a).map i) (off a)
      exact ⟨_, _, D, h, m.sees_formula _ (oω a) (support a) (oΓ a), fun _ _ => rfl⟩
  choose ρ ν D probe sees eq using this
  obtain ⟨δ, δ0, le, small⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and (nhdsWithin_le_nhds ((eventually_le_nhds pos).and
    (eventually_all.2 fun t => (tendsto_id.const_mul (D t + 1)).eventually_le_const (by simpa : _ * 0 < η))))).exists
  obtain ⟨v, V, mem, tails, h⟩ := Eventually.exists (suits.reaches probe sees g δ0)
  have c0 := (m.stage v).pos
  rw [avoiding, wide_conditions _ s _ (mem.mono sp.le), wide_conditions _ s _ g] at tails
  replace h (t n) : (fun p : ℝ × ℝ => rk (m.stage v).cell * (p.2 - η) ≤ p.1) (ρ t n (ofCut V B), ν t n (ofCut G (e B))) :=
    le_trans (by gcongr; exact small t) (h t n)
  have k (t n) := eq t V n ▸ h t n
  exact ⟨V, _, c0, mem, tails.trans (by gcongr), fun S => k (.inl S), fun a n j => k (.inr (.inl (a, j))) n, fun a => k (.inr (.inr a)) 0⟩

theorem off_act (i : SitedFieldEmbedding k F) {E : Cx F (Finset I)} (e : E.In fun j => (C.map i).within (On Rᶜ) j ⊓ On Sᶜ) {U : J → Set Site} (o : ∀ j, On (U j ∪ S)ᶜ (ω.sub j)) :
    ((ω.map i.toHom).act E).In fun j => On ((U j ∩ ⋂ a, R ∪ ⋃ l ∉ ω.corner a j, C.sites l) ∪ S)ᶜ := fun n j =>
  act_mem (ω.map i.toHom) (fun _ => i.on (On.mono (o j) (Set.compl_subset_compl.2 (Set.union_subset_union_left _ Set.inter_subset_left))))
    (fun n a => On.mono (On.inter (off_free (e n (ω.corner a j)).1) (e n _).2)
    fun _ h m => m.elim (fun m => h.1 (Set.mem_iInter.1 m.2 a)) h.2) n

end Transport

variable [Complete K] [IsRich K] [Complete F] [IsRich F] {e : SitedFieldEmbedding K F} (T : Transports e)

structure Transports.Sees (G : Cx F (Finset I)) (V : Cx K (Finset I)) (c ε η D : ℝ) {B : FreeIntComplex} (ω : Oper T.k B (Finset I) J) (φ : Formula K J) : Prop where
  below (n j) : c * (((ω.map (e.comp T.const).toHom).act G).below n j - η) ≤ ((ω.map T.const.toHom).act V).below n j
  rank : φ.rankOn (.id K) ((ω.map T.const.toHom).act V) ≤ c * (φ.rankOn e.toHom ((ω.map (e.comp T.const).toHom).act G) + η) +
    ∑ j, (D * ((ω.map T.const.toHom).act V).h 0 j - (D - ε) * c * ((ω.map (e.comp T.const).toHom).act G).h 0 j)

theorem Transports.transport {α : Type} [Finite α] (φ : α → Formula K J) {ε : ℝ} (pos : 0 < ε) : ∃ D ≥ ε,
    ∀ {I : Type} [DecidableEq I] [Fintype I] (C : CoinSiteAssignment T.k I) {w : Weight I} {P R : Set Site} {G : Cx F (Finset I)} {B : α → FreeIntComplex}
      (ω : ∀ a, Oper T.k (B a) (Finset I) J), w.IsStable → w.HasCuts →
      (∃ M, ∀ E : Cx K (Finset I), E.In (C.map T.const).cls → ∀ S, E.size S ≤ M * (C.map T.const).mass w E) →
      P.Countable → R.Countable → Disjoint P C.all → Disjoint R C.all → Disjoint P R →
      G.In ((C.map (e.comp T.const)).within (C.tame (e.comp T.const) P ⊓ On Rᶜ)) → (∀ a, C.Reads R (ω a) (φ a)) → ∀ η > 0,
        ∃ (V : Cx K (Finset I)) (c : ℝ), 0 < c ∧ V.In ((C.map T.const).within (On Rᶜ)) ∧ (∀ S, |V.euler S - c * G.euler S| ≤ c * η) ∧
          (C.map T.const).tails w 0 V ≤ c * ((C.map (e.comp T.const)).tails w 0 G + η) ∧ ∀ a, T.Sees G V c ε η D (ω a) (φ a) := by
  obtain ⟨r, r0, pad⟩ := T.exists_pad φ (half_pos pos)
  obtain ⟨D, half, big⟩ := ((eventually_ge_atTop (ε / 2)).and (eventually_all.2 fun a =>
    (eventually_ge_atTop (Nat.card (φ a).κ : ℝ)).and (eventually_ge_atTop (Nat.card (J × (φ a).κ) / r)))).exists
  refine ⟨D + ε / 2, by linarith, fun {I _ _} C {w P R G O} ω s cuts ⟨M, size⟩ cP cR dP dR d g reads η η0 => ?_⟩
  choose U oU using fun a => (reads a).indep
  obtain ⟨Y, cY, sub, yG, yφ⟩ := exists_large ((large_subset (cP.union (C.countable_all.union cR))).and
    ((eventually_countable_forall.2 fun n => eventually_all.2 fun S => large_on (G.sub n S)).and (eventually_all.2 fun a => eventually_all.2 fun j => large_on ((φ a).src j))))
  obtain ⟨R', cR', room, dR'⟩ := exists_room cY
  have src (a j) := On.inter (oU a j).1 (On.iInter ((reads a).formula j))
  obtain ⟨B, S₀, c₀, d₀, oB, rfl, mixes, pad⟩ := pad (cY.union cR') src
  choose Γ support near using pad
  obtain ⟨S, l, B', cS, dS, sp⟩ := (apt (C.map T.const) s (cR.union cR') cuts).exists_splitter (by rw [CoinSiteAssignment.all_map]; clear * - sub; sites) (cY.union cR') oB c₀ d₀
  obtain ⟨P', cP', wide, dP'⟩ := exists_room ((cY.union cR').union cS)
  obtain ⟨d₁, d₂, d₃, d₄, d₅, s₁, s₂, s₃, s₄⟩ : Disjoint (R ∪ R') C.all ∧ Disjoint (P ∪ P') (C.all ∪ (R ∪ R')) ∧ Disjoint S (C.all ∪ (R ∪ R')) ∧ Disjoint (P ∪ P') S ∧
      Disjoint P' (P ∪ C.all) ∧ C.all ∪ R ⊆ (P ∪ P')ᶜ ∧ Y ⊆ Sᶜ ∧ Y ⊆ P'ᶜ ∧ Rᶜ ∩ Y ⊆ (R ∪ R' ∪ S)ᶜ := by
    clear * - sub dR' dS dP' d dR dP; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> sites
  replace oB := On.mono oB l
  have oΓ (a j) := On.mono (near a j).1 (Set.union_subset_union_right _ l)
  have oω (a j) : On (U a j ∪ S)ᶜ ((ω a).sub j) :=
    Set.compl_union .. ▸ On.inter (oU a j).2 (On.mono (on_of_reads (reads a) j) (Set.subset_union_right.trans (sub.trans s₂)))
  have less {E : Cx K _} (h : E.In fun j => (C.map T.const).within (On (R ∪ R')ᶜ) j ⊓ On Sᶜ) : E.In fun j => (C.map T.const).within (On Rᶜ) j ⊓ On Sᶜ :=
    fun n j => ⟨⟨(h n j).1.1, On.mono (h n j).1.2 (by simp)⟩, (h n j).2⟩
  obtain ⟨δ, δ0, le, small⟩ : ∃ δ > 0, δ ≤ η ∧ δ ≤ η / ((1 - rk B)⁻¹ + 2 * Fintype.card J * D) :=
    have := (half_pos pos).trans_le half; ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨V, c, c0, v, tails, face, below, formula⟩ := exists_degeneration (G := G) (mixes oB cS (cP.union cP') (wide.mono Set.subset_union_right) d₄).some s cuts _
    (room.mono Set.subset_union_right) d₁ d₂ (cP.union cP') cS oB d₃ d₄ sp size
    (fun n j => ⟨(g n j).1, plain_mono (fun _ _ _ y => by exact ⟨y.1.1, Set.compl_union .. ▸ On.inter y.1.2 y.2⟩) Set.subset_union_left
      (C.tame_off cP dP (g n j).2.1 (On.mono (yG n j) s₃) cP' d₅), On.mono (On.inter (g n j).2.2 (yG n j)) s₄⟩) ω support
    (fun a j => On.mono (on_of_reads (reads a) j) s₁)
    (fun a x j => On.mono (oΓ a j) (Set.union_subset (fun _ m => s₁ (free_subset _ (Set.mem_iInter.1 m.2 x))) d₄.subset_compl_left))
    (fun a j S => On.mono ((reads a).oper j S) (Set.union_subset_union_left _ Set.subset_union_left))
    (fun a E h n j => (On.indep_compl (T.const.on (oΓ a j)) (off_act T.const (less h) (oω a) n j)).symm) δ0
  refine ⟨V, c, c0, (less v).mono fun _ => inf_le_left, fun S => (abs_euler_le (face S)).trans (by gcongr), tails.trans (by gcongr),
    fun a => ⟨fun n j => le_trans (by gcongr) (below a n j), ?_⟩⟩
  have x := off_act T.const (less v) (oω a)
  have y := off_act (C := C) (E := G) (e.comp T.const) (fun n j => ⟨⟨(g n j).1, (g n j).2.2⟩, On.mono (yG n j) s₂⟩) (oω a)
  have p := formula a
  rw [formulaTestValue_eq _ _ (fun n j => (On.indep_compl (T.const.on (oΓ a j)) (x n j)).symm) fun n j => (On.indep_compl (On.inr oB) (x n j)).symm,
    formulaTestValue_eq _ _ (fun n j => (On.indep_compl (e.on (T.const.on (oΓ a j))) (y n j)).symm) fun n j => (On.indep_compl (e.on (On.inr oB)) (y n j)).symm] at p
  simp only [Emb.rk_eq] at p
  have k {Ω : Lin} [Tensor Ω] (f : SitedFieldEmbedding K Ω) {Y} (y) := abs_rankMod_sub_le (Y := Y) (φ a) f ((support a).map T.const)
    (fun j => (On.indep_compl oB (On.mono (yφ a j) s₂)).symm) y fun j => ⟨On.inl (src a j), On.inr oB, T.const.on (oΓ a j), (near a j).2⟩
  have := (half_pos pos).trans_le half
  rw [le_div_iff₀' (by positivity)] at small
  exact (rank_defect_le_cohomology c0 δ0.le r0 ⟨by simp, (big a).1⟩ (fun j => ⟨rk_nonneg _, (rk_le_card _).trans ((div_le_iff₀ r0).1 (big a).2)⟩) (below a) p
    (k (.id K) x) (k e y)).trans (by gcongr)

end SteinbergForms.Descent
