import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Layers
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.DepthRange
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Defs

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling Cover.Lengths
open Cover.Rational (Spanned)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {n : ℕ} [n.AtLeastTwo] {ι κ : Type} [Finite ι] [Fintype κ] {C : ι → Chart n} {Q : Common C} {θ Θ v ε e : ℝ} {L R : Set Site} {B : Family C κ} {N : Q.F.Mod κ}

theorem Common.exists_hall {q} (m : Q.Mem B) (r : (C q).Reads (B q)) (cL : L.Countable) (dL : Disjoint (allSites C) L) (oB : ∀ y, On L (B q y)) (sN : Spanned Q.k N)
    (iN : N ≤ ball 0) (oN : Lies L N) (pθ : 0 ≤ θ) (pΘ : 0 < Θ) (lo : 0 ≤ v) (hi : v ≤ Nat.card κ) (pε : 0 < ε) (D E) : letI := (C q).datum
    ∃ S X, Spanned Q.k S ∧ S ≤ N ∧ Lies (allSites C)ᶜ S ∧ rk (span S) ≤ v ∧ X ≤ lat (germs (C q).Y D E) ∧ lat (germs (C q).Y D E) ≲ X ∧ Lies (C q).Y.sites X ∧
      v * len (lat (germs (C q).Y D E)) X + len (Q.mod q N ⊡ X) ((ball Θ ⊔ twist θ (Q.mod q N) ⊔ sub (value (C q).Y (B q))).left _) ≤
        len (Q.mod q S ⊡ lat (germs (C q).Y D E)) ((ball Θ ⊔ twist θ (Q.mod q N) ⊔ sub (value (C q).Y (B q))).left _) + ε := by
  let := (C q).datum
  have cA := countable_allSites (C := C); have sA : (C q).Y.sites ⊆ _ := subset_allSites q; have oX := on_germs (C q).Y D E
  obtain ⟨φ, -, kφ, -, oφ, -, -, -, eφ⟩ := sN.exists_basis Q.ground κ (rk_le_card _) cA
  obtain ⟨W, sW, cW, oφ⟩ := On.exists_countable oφ
  obtain ⟨Z, kZ, oZ, eZ⟩ : ∃ Z : Q.F.Sub (κ ⊕ κ), Q.k Z ∧ On W Z ∧ (ball Θ ⊔ sub Z).comap .inl = ball Θ ⊔ twist θ N := by
    have scalar t : Q.k (scalarMap t : Q.F.Map κ κ).graph := by rw [graph_scalarMap]; exact Class.inter _ fun _ => Class.comap _ (Q.ground.scalar t)
    exact ⟨_, Class.HasMap.image (.pair (.comp (scalar θ) kφ) (scalar Θ)) (Class.top _), Class.HasMap.image (.pair (.comp (on_scalarMap ..) oφ) (on_scalarMap ..)) (Class.top _),
      by rw [act_eq_comap, act_comp, eφ, act_scalarMap]⟩
  replace eZ : (ball Θ ⊔ sub (Q.emb q Z)).comap .inl = ball Θ ⊔ twist θ (Q.mod q N) := by simpa using congr(Q.mod q $eZ)
  replace oZ := (Q.emb q).on oZ
  replace r := (Reads.const (Y := (C q).Y) (X := Q.emb q Z) (by sites)).sup (Reads.map r Mat.inl)
  have i {K : Lin} [Tensor K] [ValuedField K] {M : K.Mod κ} (l : M ≤ ball 0) : (Lin.Map.ofMat .inl : K.Map κ (κ ⊕ κ)).act M ≤ ball 0 := by grw [l, act_ofMat, map_ball_le]
  obtain ⟨G, X, kG, oG, rG, lX, wX, oX', hall⟩ := exists_hall_rational (Q.scales q) Q.ground.1 ((Lin.Map.ofMat .inl).comp φ) (Class.HasMap.comp (.ofMat _) kφ)
    ((act_comp ..).trans_le (i (eφ.trans_le iN))) (cL.union cW) cA (by sites) sA (Class.HasMap.comp (.ofMat _) (On.inr oφ)) (show Lies _ (lat (germs (C q).Y D E)) by sites)
    (r.on (cL.union cW) (by sites)) (lat_le_ball _) pΘ lo hi pε fun g S cS dS fix δ pδ => by
      obtain ⟨_, k, o, u, p, near⟩ := Q.flip ((Q.const Z).sup (Q.map .inl m)) cS (C q).Y.countable dS fix δ pδ
      obtain ⟨f, rfl, i⟩ := exists_unit_turn p u
      have e (Y : (C q).K.Sub (κ ⊕ κ)) : turn (Q.emb q f.graph) Y = ((Q.emb q).onMap (diag _ f)).image Y := by
        rw [Hom.map_graph]; ext; simp [-Sum.forall, mem_turn, Lin.Map.mem_graph, funext_iff, diag_apply, Unique.forall_iff]
      refine ⟨diag _ f, on_diag k, by rw [← ball_pow, act_diag_eq, i], (((Reads.const ?_).relImage r).dist_eq (r.perm fun s m => fix s (Set.disjoint_right.1 dS m))).trans_le ?_⟩
      · exact on_onMap _ (on_diag o)
      · simpa only [e, Lin.Map.image] using near q
  have le : φ.act (lat G) ≤ N := eφ ▸ act_mono φ (lat_le_ball G)
  have e {M : Q.F.Mod κ} {X : (C q).K.Mod (Fin ((C q).Y.dim (.std n E)))} (l : M ≤ ball 0) (o : Lies (C q).Y.sitesᶜ M) (x : X ≤ ball 0) (s : Lies (C q).Y.sites X) (B') :
      len (Q.mod q ((Lin.Map.ofMat .inl).act M) ⊡ X) ((ball Θ ⊔ sub (Q.emb q Z ⊔ Lin.Sub.map .inl B')).left _) = len (Q.mod q M ⊡ X) ((ball Θ ⊔ twist θ (Q.mod q N) ⊔ sub B').left _) := by
    rw [mod_act, Hom.onMap_ofMat, len_act_product _ (i (by simpa using (Q.mod q).mono l)) x le_sup_left s (Class.HasMap.ofMat _) (by simpa), preact_mat, comap_inl_sup, eZ]
  rw [act_comp, act_comp, eφ, e iN (by sites) (lX.trans (lat_le_ball _)) oX', e (le.trans iN) (by sites) (lat_le_ball _) (by sites)] at hall
  exact ⟨_, X, (Q.ground.lat kG).act kφ, le, by sites, by grw [span_act, φ.rk_image_le, span_lat, rG], lX, wX, oX', hall⟩

theorem FrameWithKernels.eventually_stem [Nonempty ι] (T : FrameWithKernels Q) (pΘ : 0 < Θ) (pe : 0 < e) (cR : R.Countable) (d : Disjoint R T.sites) :
    ∀ᶠ β in T.thin, ∃ S : Stem Q Θ e, S.IsRationalFormOf T β ∧ Disjoint R S.U ∧ rk S.X = rk T.space := by
  obtain ⟨ε, pε, ε₁, ε₂⟩ := exists_small (p := fun ε => ε ≤ 1 ∧ 8 * ε ≤ e) ((near_zero one_pos).and (near_zero (by simpa)))
  let q := Classical.arbitrary ι
  have dA : Disjoint (allSites C) T.sites := Set.disjoint_iUnion_left.2 T.off
  filter_upwards [T.exc_eq, T.list (ε ^ 2) (by positivity)] with β ⟨pμ, rank⟩ list
  obtain ⟨c, list⟩ := list q
  obtain ⟨V, φ, X, kφ, kX, sV, dV, oφ, range, rX, bal⟩ := Q.exists_balanced (T.mem β) T.rational pμ pΘ
    (pμ.trans_le (by simpa using (C q).mean.mono fun y => (rank q y).ge.trans (excess_le_rk₂ ..))) pε ε₁ T.countable ((countable_allSites (C := C)).union cR) (by sites)
    (T.on β) T.on_space (T.le β) rank q list
  refine ⟨⟨V, X, _, _, kX, by sites, fun p => (bal p).mono pΘ le_rfl (by gcongr), ?_, fun p => ?_, fun p => ?_⟩, ⟨rfl, sV, φ, kφ, oφ, range, rfl⟩, by dsimp only; sites, rX⟩
  · simpa [Lin.Map.preimage, relPreimage] using Q.map .fst (Q.inf (Q.comap .snd (T.mem β)) (Q.const φ.graph))
  · have := T.old β p; unfold Lin.Map.preimage relPreimage; infer_instance
  let := (C p).datum
  have r := reads_preimage (T.reads β p) _ (on_onMap (Q.emb p) (On.mono (show On (allSites C)ᶜ φ.graph by sites) (Set.compl_subset_compl.2 (subset_allSites p))))
  rwa [← r.value_eq] at r

namespace Stem.IsRationalFormOf
variable {S : Stem Q Θ e} {T : FrameWithKernels Q} {β} (h : S.IsRationalFormOf T β) {p : ι} {u : Fin 2 → ℝ}
omit [Finite ι]
include h

theorem hasFewSections_rational (k : letI := (C p).datum; HasFewSections₂ (C p).Y (Q.emb p T.space) (T.K β p) ((C p).div u) v ε) : (C p).HasFewSections (S.A p) u v ε := by
  obtain ⟨-, -, φ, -, o, r, e⟩ := h
  let := (C p).datum
  rw [e]; exact k.preimage _ (by simp [← r, Hom.map_image]) (on_onMap _ (On.mono o (S.off.mono_left (subset_allSites p)).subset_compl_left))

theorem line {ρ} (oB : ∀ y, On L (B p y)) (d : Disjoint L S.U) (k : letI := (C p).datum
    HasFewSections₂ (C p).Y ((Q.emb p T.space).pow _) (fun y => B p y ⊔ (T.K β p y).pow _) ((C p).div u) v ε ∧
      ∃ G, exc ((Q.emb p T.space).pow _) G ≤ ρ ∧ ((C p).mean fun y => exc G (B p y ⊔ (T.K β p y).pow _)) ≤ ε) :
    (C p).HasFewSections (fun y => B p y ⊔ (S.A p y).pow _) u v ε ∧ ∃ G, exc ⊤ G ≤ ρ ∧ ((C p).mean fun y => exc G (B p y ⊔ (S.A p y).pow _)) ≤ ε := by
  obtain ⟨-, l, φ, -, o, range, eA⟩ := h
  let := (C p).datum
  obtain ⟨few, G, rG, near⟩ := k
  replace o := on_onMap (Q.emb p) o; have := T.on β p
  replace range : ((Q.emb p).onMap φ).range = Q.emb p T.space := by simp [← range, Hom.map_image]
  have r := (range_diag (κ := κ) _).trans (congrArg _ range)
  have e y := preimage_diag ((Q.emb p).onMap φ) ((T.le β p y).trans range.ge) (oB y) (by sites) (by sites)
  simp only [eA, ← e]
  exact ⟨few.preimage _ r.le (on_diag (On.mono o (S.off.mono_left (subset_allSites p)).subset_compl_left)), (diag _ ((Q.emb p).onMap φ)).preimage G, by rwa [← excess_range₂, r],
    ((C p).mean.mono fun y => Lin.Map.excess_preimage_le₄ ..).trans near⟩

theorem box {Γ} {Z : _ → _} (oZ : ∀ y, On L (Z y)) (d : Disjoint L S.U) (oΓ : On (L ∪ T.sites) Γ) (k : ∀ᶠ y in (C p).mean.ae, Γ ≤ T.K β p y ⊔ Z y) :
    ∃ Δ, On (L ∪ S.U) Δ ∧ exc (Q.emb p S.X) Δ ≤ exc (Q.emb p T.space) Γ ∧ ∀ᶠ y in (C p).mean.ae, Δ ≤ S.A p y ⊔ Z y := by
  obtain ⟨-, l, φ, -, o, r, e⟩ := h
  replace o := on_onMap (Q.emb p) o; have := T.on β p
  refine ⟨((Q.emb p).onMap φ).preimage Γ, Class.HasMap.preimage (On.inr o) (by sites), by grw [le_top (a := Q.emb p S.X), ← excess_range₂]; simp [← r, Hom.map_image], k.mono fun y h => ?_⟩
  simpa [e] using (Lin.Map.preimage_mono _ (by simpa using h)).trans (preimage_sup_pow ((Q.emb p).onMap φ) (T.K β p y) _ (oZ y))

end Stem.IsRationalFormOf

theorem Chart.HasFewSections.narrow {C : Chart n} {A : C.Pt → C.K.Sub Unit} {D E μ γ} (h : C.HasFewSections A D (μ * v) (μ * e)) (r : C.Reads A) (pθ : 0 < θ) (pμ : 0 < μ) (l : D ≤ E)
    (k : v + C.vol E * e ≤ (1 + γ) * C.vol D) : letI := C.datum
    len ((lat (germs C.Y (C.weight D) (C.weight E))).right Unit) ((ball θ ⊔ sub (value C.Y A)).left _) ≤ θ * μ * (1 + γ) * rk (germs C.Y (C.weight D) (C.weight E)) := by
  let := C.datum
  refine (HasFewSections₂.len_le (u := C.weight D) h r pθ _).trans ?_
  rw [rk_germs _ (C.weight_mono l), ← C.vol_eq, ← C.vol_eq]; linear_combination θ * μ * k

set_option maxHeartbeats 600000 in
theorem FrameWithKernels.eventually_fills [Nonempty ι] (T : FrameWithKernels Q) {N m : ℕ} {B : Family C (Fin (N + 1))} {D s γ γ' c ρ ξ k : ℝ} {w : Fin 2 → ℝ} {l l' v : ι → ℝ}
    (sol : ∀ p, T.Solves p (B p) (fun y => ball D ⊔ sub (B p y)) L (fun _ => ε) (w + fun _ => ε) (D + θ) e k (l p))
    (ins : ∀ p, ((C p).mean fun y => len (sol p).S (ball D ⊔ sub (B p y ⊔ ((sol p).Z y).pow _))) ≤ e * θ * (sol p).ν) (mB : Q.Mem B) (rB : ∀ p, (C p).Reads (B p))
    (oB : ∀ p y, On L (B p y)) (cL : L.Countable) (dL : Disjoint (allSites C) L) (dT : Disjoint L T.sites) (one : ∀ p, ((C p).mean fun y => max (exc ⊤ (B p y) - 1) 0) ≤ γ)
    (pw : 0 ≤ w) (pθ : 0 < θ) (pD : 0 ≤ D) (ms : m * s = θ) (ps : 0 < s) (sθ : s ≤ γ * θ) (g : 0 < γ) (g₁ : γ ≤ 1) (g' : 0 < γ') (pc : 0 < c) (pξ : 0 < ξ)
    (e₁ : e ≤ γ ^ 2) (e₂ : e * θ ≤ γ * s) (e₃ : (ρ + 1) / c + e ≤ ξ) (few : ∀ᶠ β in T.thin, ∀ p, letI := (C p).datum
      HasFewSections₂ (C p).Y (Q.emb p T.space) (T.K β p) ((C p).div fun _ => ε) (T.μ β * v p) (T.μ β * e) ∧ ∃ u v,
      HasFewSections₂ (C p).Y ((Q.emb p T.space).pow _) (fun y => B p y ⊔ (T.K β p y).pow _) ((C p).div u) v (T.μ β * e) ∧
      ∃ G, exc ((Q.emb p T.space).pow _) G ≤ ρ * rk T.space ∧ ((C p).mean fun y => exc G (B p y ⊔ (T.K β p y).pow _)) ≤ T.μ β * e)
    (hv : ∀ p, v p + (C p).vol (w + fun _ => ε) * e ≤ (1 + γ') * (C p).vol fun _ => ε)
    (hl : ∀ p, (1 + γ) * (l' p + γ * θ) + θ * (C p).vol (w + fun _ => ε) * (γ' * k + ξ + γ * (4 * k + 9 * c + 6)) ≤ l p) :
    ∀ᶠ β in T.thin, ∃ (e : ℝ) (S : Stem Q (D + θ) e), S.IsRationalFormOf T β ∧ Disjoint S.U L ∧ ∃ M, S.Fills B D θ ξ (Nat.card ι * k) ε w l' M := by
  let := Fintype.ofFinite ι
  have pν p := (sol p).pos; have cA := countable_allSites (C := C)
  have pk := nonneg_of_mul_nonneg_left ((rk_nonneg _).trans (sol (Classical.arbitrary ι)).rk_le) (pν _)
  choose W sW cW oS using fun p => Lies.exists_countable (sol p).lies
  obtain ⟨R, cR, dR, sR⟩ : ∃ R : Set Site, R.Countable ∧ Disjoint R T.sites ∧ ∀ p, (sol p).sites ∪ W p ⊆ R :=
    ⟨_, Set.countable_iUnion fun p => (sol p).countable.union (cW p), Set.disjoint_iUnion_left.2 fun p => by have := (sol p).off; have := sW p; sites, Set.subset_iUnion _⟩
  obtain ⟨ν, p₀, least⟩ := exists_small (eventually_all.2 fun p => near_zero (f := fun x => x) (g := fun _ => (sol p).ν) (pν p))
  obtain ⟨x, px, x₁, x₂⟩ := exists_small (p := fun x => x * θ ≤ γ ^ 2 * s ∧ x ≤ γ * ν) ((near_zero (by simp; positivity)).and (near_zero (by positivity)))
  filter_upwards [T.eventually_stem (Θ := D + θ) (e := x * θ / (D + θ)) (by positivity) (by positivity) (cL.union cR) (dT.union_left dR), few,
    eventually_all.2 (sol · |>.box),
    (T.small.const_mul (k : ℝ)).eventually_le_const (u := 1) (by simp)] with β ⟨S, of, dS, rX⟩ few boxes μk
  refine ⟨_, S, of, by sites, ?_⟩
  have bal p := (S.balanced p).mono (e' := x) pθ (le_add_of_nonneg_left pD) (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨pμ, -, pX, -⟩ := (bal (Classical.arbitrary ι)).pos
  have cU := (bal (Classical.arbitrary ι)).countable; have oA p := (bal p).on
  have oX : On S.U S.X := by simpa using (bal (Classical.arbitrary ι)).on_space
  rw [(Q.emb _).rk_eq] at pX; rw [← of.1] at few μk
  have iX : (lat S.X).pow (Fin (N + 1)) ≤ ball 0 := by grw [lat_le_ball, ball_pow]
  have dA := S.off; have mA := mB.sup (S.mem.pow _)
  obtain ⟨M, mem, sM, oM, opt⟩ := Q.exists_optimal (Z := ball D) (c := rk S.X * (c / S.μ)) (ε := rk S.X * (γ * s * ν)) mA 1 D ⟨le_rfl, by gcongr; linarith⟩
    (twist_le ((lat S.X).pow _) (by positivity : 0 ≤ D + θ)) (within_twist ..) (iX.trans (by gcongr; linarith)) (by grw [iX]; simpa using ball_le_ball (by linarith))
    (by positivity) (by positivity) (cL.union cU) (cA.union (cR.mono (Set.sdiff_subset (t := L)))) (by sites) (by sites)
    ⟨Q.spanned_ball D, (Q.ground.lat S.rational).pow.twist Q.ground _, (Q.ground.lat S.rational).pow⟩
  replace opt p : Optimal (C p).mean (rk S.X * (c / S.μ)) (rk S.X * (γ * s * ν)) (Q.mod p (twist (D + θ) ((lat S.X).pow _))) ((lat (Q.emb p S.X)).pow _)
      (fun y => ball D ⊔ sub (B p y ⊔ (S.A p y).pow _)) (Q.mod p M) := by
    have h := opt p
    rw [Lax.map_pow (Q.mod p).toLax, IsScalingEmbedding.mod_lat, IsScalingEmbedding.mod_ball, div_one] at h; simpa only [Lin.Sub.comap_one] using h
  obtain ⟨V, sV, cV, oM⟩ := Lies.exists_countable oM
  have iM := mem.2.trans iX
  have int p {M : Q.F.Mod (Fin (N + 1))} (i : M ≤ ball 0) : Q.mod p M ≤ ball 0 := by simpa using (Q.mod p).mono i
  have out p : ((C p).mean fun y => layer s (Q.mod p M) (ball D ⊔ sub (B p y ⊔ (S.A p y).pow _))) ≤ s * (S.μ * ξ) := by
    obtain ⟨-, _, _, h⟩ := few p
    obtain ⟨-, G, a, b⟩ := of.line (oB p) (by sites) h
    refine le_of_mul_le_mul_left (((opt p).layer_below ps.le (by positivity) G fun _ => le_sup_right).trans ?_) (mul_pos pX (div_pos pc pμ))
    grw [a, b, ← rX, ← e₃, g₁, show ν ≤ 1 by linarith [least p, (sol p).small.1, pν p]]; apply le_of_eq; field_simp; ring
  have r p := letI := (C p).datum; (rB p).sup (Reads.pow (ι := Fin (N + 1)) (S.reads p))
  choose G X sG le oG rG lX wX oX' hall using fun p => Q.exists_hall (q := p) (θ := θ) (Θ := D + θ) (v := k * S.μ) (ε := S.μ * (γ * θ)) mA
    (by let := (C p).datum; have k := r p; rwa [← k.value_eq] at k) ((cL.union cU).union cV) (by have := S.off; sites) (by sites) (sM.twist Q.ground s)
    ((twist_le _ ps.le).trans iM) (by sites) pθ.le (by positivity) (by positivity) (μk.trans (by simp)) (by positivity) ((C p).weight fun _ => ε) ((C p).weight (w + fun _ => ε))
  have all := Finset.sup_le (s := .univ) fun p _ => le p
  have iG := all.trans ((twist_le _ ps.le).trans iM)
  have e p : Q.mod p (twist s M) = twist s (Q.mod p M) := by simp
  refine ⟨_, Finset.sup_induction (by simpa using Q.ground.lat (ι := Fin (N + 1)) (Class.bot _)) (fun _ a _ => a.sup) fun p _ => sG p, iG, Class.finsetSup _ fun p _ => oG p,
    ?_, fun p => le_of_mul_le_mul_left (le_trans ?_ (out p)) ps, fun p => ?_⟩
  · rw [Hom.map_finsetSup]; exact (Finset.apply_sup_le_sum (f := rk) (by simp) (rk_sup_le ..) _).trans ((Finset.sum_le_sum fun p _ => rG p).trans_eq (by simp [mul_assoc]))
  · rw [← Weight.const_mul]
    refine (C p).mean.mono (fun y => le_trans (mul_le_mul_of_nonneg_left ?_ ps.le) (gens_le_layer ps.le (torsion (int p iM) le_sup_left))) (by fun_prop) (bdd_layer ps.le _ _)
    exact gens_mono (e p ▸ (Q.mod p).mono all) (by gcongr; linarith) (le_sup_of_le_right ((twist_le _ ps.le).trans (int p iM))).within
  let := (C p).datum
  have sA : (C p).Y.sites ⊆ _ := subset_allSites p; have pν := pν p
  have off : Disjoint ((C p).Y.sites ∪ T.sites ∪ L) _ := (sol p).off
  replace sW : W p ⊆ ((C p).Y.sites ∪ T.sites)ᶜ := sW p
  replace sR := sR p; replace oS := oS p; replace hall := hall p; replace opt := opt p
  have DE := (C p).weight_mono (le_add_of_nonneg_left pw : (fun _ => ε) ≤ _)
  obtain ⟨Γ, oΓ, rΓ, box⟩ := of.box (sol p).on (by sites) (sol p).on_Γ (boxes p)
  have := S.old p
  have win := (bal p).window (γ' := γ') (k := k) (ξ := ξ) (c := c) (R := L ∪ (C p).Y.sites ∪ V \ S.U) (N := Q.mod p M) (S.reads p) (by sites) (germs_le _) (on_germs ..)
    (lX p) (wX p) (oX' p) (Chart.HasFewSections.narrow (of.hasFewSections_rational (few p).1) (S.reads p) pθ pμ (le_add_of_nonneg_left pw) (hv p))
    g' (rB p) (sol p).reads (sol p).countable ((cL.union (C p).Y.countable).union (cV.mono Set.sdiff_subset)) (by sites) (by sites) (by sites) (sol p).on (by sites) oΓ (by sites)
    ((Q.scales p).lies_mod.2 (by sites)) (sol p).exc_eq box pν (by grw [rΓ, (sol p).corank, (Q.emb p).rk_eq, ← rX, e₁]) g g₁ ⟨(sol p).small.1, (sol p).small.2⟩ ms ps sθ pD x₁
    (by grw [x₂, least p]) (sol p).le (int p iM) (opt.within.trans_le opt.mem.1) (sol p).rk_le (one p) (by grw [ins, e₂]) pc.le (out p) fun M l => by
      grw [opt.layer_above ps.le (by positivity) l, least p, (Q.emb p).rk_eq]; linarith
  have spans := (sol p).spans
  dsimp only [probe, Chart.div_eq] at spans
  rw [jet_lat _ DE, ← ball_left, Lax.map_left, ← left_sup, ((rB p).sup (Reads.pow (ι := Fin (N + 1)) (sol p).reads)).value_eq] at spans
  have oJ := on_germs (C p).Y ((C p).weight fun _ => ε) ((C p).weight (w + fun _ => ε))
  have o₁ := (Q.scales p).lies_mod.2 (oG p)
  have o₂ : Lies (allSites C)ᶜ (Q.mod p (Finset.univ.sup G)) := (Q.scales p).lies_mod.2 (Class.finsetSup _ fun p _ => oG p)
  have m := len_mono (product_mono_left (Z := lat (germs (C p).Y ((C p).weight fun _ => ε) ((C p).weight (w + fun _ => ε))))
    ((Q.mod p).mono (Finset.le_sup (f := G) (Finset.mem_univ p))))
    (left_mono (sup_le_sup_right (sup_le_sup_left ((twist θ).mono ((Q.mod p).mono all)) (ball (D + θ))) (sub (value (C p).Y fun y => B p y ⊔ (S.A p y).pow _))))
    (within_left (product_le_ball (int p iG) (lat_le_ball _)) (le_sup_of_le_left le_sup_left))
  replace hall := hall.trans (add_le_add_left m _)
  rw [e, (r p).value_eq] at hall; rw [(r p).value_eq]
  replace hl := hl p; rw [← (C p).vol_eq] at win
  have z := len_nonneg (lat (germs (C p).Y ((C p).weight fun _ => ε) ((C p).weight (w + fun _ => ε)))) (X p)
  generalize (sol p).ν = ν at win spans pν
  exact le_of_mul_le_mul_left (by linear_combination win + S.μ * spans + ν * ((1 + γ) * hall + S.μ * hl + γ * k * S.μ * z)) (by positivity : 0 < ν * (1 + γ))

theorem Twigs.Lifts.filled [Nonempty ι] {X : Twigs Q} (h : X.Lifts) : X.Filled := fun w₀ pw b pb => by
  filter_upwards [h w₀ pw _ (half_pos pb), self_mem_nhdsWithin] with ε ⟨k, h⟩ (pε : 0 < ε)
  refine ⟨⌈Nat.card ι * k⌉₊, ?_⟩
  filter_upwards [h, eventually_all.2 fun i => ((continuous_apply i).tendsto w₀).eventually_const_lt (pw i)] with w h pw
  have pV p := (C p).vol_pos (w := fun _ => ε) fun _ => pε
  obtain ⟨γ', g', hγ'⟩ := exists_small (eventually_all.2 fun p => near_zero (f := fun x => (C p).vol (w + fun _ => ε) * (x * k + x)) (g := fun _ => b / 4) (by simp; positivity))
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun p => near_zero (f := fun x => (C p).vol fun _ => ε + x)
    (g := fun _ => (C p).vol (fun _ => ε) + (C p).vol (fun _ => ε) * γ' / 2) (by simpa using mul_pos (pV p) g')] with δ₀ (pδ : 0 < δ₀) hδ ξ pξ θ θ₁
  have pθ := one_pos.trans_le θ₁
  obtain ⟨x, px, x₁, x₂⟩ : ∃ x > 0, x ≤ ξ ∧ x ≤ γ' := ⟨min ξ γ', by positivity, by simp⟩
  obtain ⟨ρ, pρ, hρ⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun p => eventually_ge_atTop ((C p).vol (w + fun _ => δ₀) / (C p).vol (fun _ => δ₀) + 1))).exists
  obtain ⟨c, pc, ec⟩ : ∃ c > 0, (ρ + 1) / c = x / 2 := ⟨(ρ + 1) / (x / 2), by positivity, by field_simp⟩
  obtain ⟨γ, g, g₁, hγ⟩ := exists_small ((near_zero (f := fun x => x) (g := fun _ => 1) one_pos).and (eventually_all.2 fun p =>
    near_zero (f := fun x => x * ((C p).vol w - b + 1 + x + (C p).vol (w + fun _ => ε) * (4 * k + 9 * c + 6))) (g := fun _ => b / 4) (by simp; positivity)))
  obtain ⟨m, pm, sθ⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat θ).eventually_le_const (mul_pos g pθ))).exists
  obtain ⟨e, pe, e₁, e₂, e₃, he⟩ := exists_small (p := fun e => e ≤ γ ^ 2 ∧ e * θ ≤ γ * (θ / m) ∧ e ≤ x / 2 ∧
      ∀ p, e + (C p).vol (w + fun _ => ε) * e ≤ (C p).vol (fun _ => ε) * γ' / 2) ((near_zero (by positivity)).and <| (near_zero (by rw [zero_mul]; positivity)).and <|
        (near_zero (half_pos px)).and <| eventually_all.2 fun p => near_zero (by simpa using mul_pos (pV p) g'))
  filter_upwards [h δ₀ pδ e pe, X.product_line_bound pw δ₀ pδ ε pε e pe, near_zero (f := fun x => x) (g := fun _ => γ) g] with δ h line δγ N U B D pD cU dU oB lB win T mT dT
  choose sol ins using fun p => h _ U B θ θ₁ D pD cU dU oB lB T mT dT p (win p).1
  have dp p := dU.mono_left (subset_allSites p)
  have := T.neBot
  refine (T.eventually_fills (l' := fun p => θ * ((C p).vol w - b)) (ρ := ρ) (m := m) sol ins (X.mem (X.line lB)) (fun p => X.reads p (X.line lB) cU (dp p) (oB p)) oB cU dU dT
    (fun p => (win p).2.trans δγ) (pw · |>.le) pθ pD (by field_simp) (by positivity) sθ g g₁ g' pc px e₁ e₂ (by linarith only [ec, e₃])
    (((X.few mT ε pε e pe).and (eventually_all.2 fun p => line T mT B lB p U cU (dp p) dT (oB p))).mono fun β h p => ⟨h.1 p, _, _,
      (h.2 p).imp_right <| .imp fun _ => And.imp_left (·.trans (mul_le_mul_of_nonneg_right (hρ p) (rk_nonneg _)))⟩) (fun p => by linear_combination hδ p + he p)
    fun p => by have := (C p).vol_nonneg (w + fun _ => ε); linear_combination θ * (hγ' p + hγ p + (C p).vol (w + fun _ => ε) * x₂)).frequently.mono ?_
  rintro β ⟨_, S, of, d, M, f⟩
  have := (S.balanced (Classical.arbitrary ι)).pos.1
  exact ⟨_, S, of, d, M, { f with
    rk_le := f.rk_le.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) this.le)
    inside p := ((C p).mean.mono fun y => gens_anti _ (by gcongr)).trans ((f.inside p).trans (by gcongr)) }⟩

end SteinbergForms.Canonical
