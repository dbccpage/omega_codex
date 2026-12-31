import Gln.GaussianModel.RankTwo.FatPointMass.Parameters
import Gln.GaussianModel.RankTwo.FatPointMass.Statements
import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.RandomCentre

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Finset Filter Real Points

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] {S : GenericSurface Ω} {α : Type} (P : Layout S.sites α) (m : α → Member)

theorem map_ballIdeal {L L' : Lin} (φ : Hom L L') {n} (r) (Z : Option (Fin n) → _) : φ (ballIdeal r Z) = ballIdeal r fun i => φ (Z i) := by simp [ballIdeal]

theorem Clusters.rawHull_le [Complete k] {C ρ δ} (h : Clusters S C ρ δ) (z : SitedFieldEmbedding Ω k) {n} (r) (u : Option (Fin n) → Finset α) (t) {Λ : ℝ} (l : 1 ≤ Λ) :
    rawHull (Fun.const k).range Λ (Fun.const k (z (ballIdeal r fun i => P.ker (u i) fun a => S.member (m a)))) (S.moving z (P.ker t fun a => S.member (m a))) ≤
      h.ν fun c => c.w fun y => c.w.hull Λ (ballIdeal r fun i => c.ker P m (u i) y) (c.ker P m t) := by
  have := h.isMean
  refine h.ν.const_le (fun c => ?_) (.of_mem fun c => c.w.mem_Icc fun _ => hull_mem _ (by positivity) ..)
  have v : c.Q.Values c.w (fnOver S c.f (ballIdeal r fun i => P.ker (u i) fun a => S.member (m a))) fun y => ballIdeal r fun i => c.ker P m (u i) y := by
    rw [← fnEmb_apply, map_ballIdeal]
    refine Tracks.sup ?_ (c.values_ker P m _)
    unfold atLeast
    induction powersetCard r (univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => exact c.Q.values_bot _
    | cons s _ x ih =>
      simp only [sup_cons]; refine Tracks.sup ?_ ih; clear x
      induction s using Finset.cons_induction with
      | empty => exact c.Q.values_top _
      | cons _ _ _ ih => simp only [inf_cons]; exact Tracks.inf (c.values_ker P m _) ih
  simpa [P.kernel_eq, GenericSurface.moving, fnOver] using c.w.le_of_forall_pos fun ε e => hull_centre_le (fun a : t => P.p a) (m ·) c.generic v z l e

theorem exists_perm_ideal {n r} {u : Option (Fin n) → Finset α} (d : Pairwise fun i j => Disjoint (u i) (u j)) {A A' : Ω.Sub Unit} {U T} {g : ℕ → _} (c : Copies U T g)
    (o : On T A) (o' : On U A') (e : ∀ i, sys ⊤ A = S.prod ((u (some i)).val.map m)) (e' : sys ⊤ A' = S.prod ((u none).val.map m)) :
    ∃ q, perm q (ballIdeal r fun i => P.ker (u i) fun a => S.member (m a)) = atLeast (range n) (fun i => perm (g i) A) r ⊔ A' ∧
      perm q (univ.sup fun i => P.ker (u i) fun a => S.member (m a)) = (range n).sup (fun i => perm (g i) A) ⊔ A' := by
  obtain ⟨q, h⟩ := exists_perm_factors (X := fun i => P.ker (u i) fun a => S.member (m a)) (Y := fun i => i.elim A' fun i => perm (g i) A)
    (T := fun i => i.elim U fun i => g i '' T) (fun i j n => P.disjoint_support (d n))
    (by rintro (_ | i) (_ | j) n; exacts [(n rfl).elim, c.shared _, (c.shared _).symm, c.pairwise (by simpa [Fin.val_inj] using n)])
    (fun _ => P.on_ker (fun _ => S.on_member _) _) (by rintro (_ | i); exacts [o', On.image o _])
    (by rintro (_ | i) <;> rw [P.sys_ker]; exacts [e'.symm, by rw [← e, ← sys_perm (g i)]; simp])
  have : range n = univ.map (Fin.valEmbedding (n := n)) := by ext; simp
  rw [this, atLeast_map, sup_map]
  exact ⟨q, by simp [ballIdeal, h], by simp [h, univ_option, insertNone, sup_comm, Function.comp_def]⟩

theorem IsCoarse.mild {K b W s A} (h : IsCoarse S K b s A) (w : Member.degree s 1 ≤ W * b) : Mild K W b s :=
  ⟨h.card, fun m k => ⟨h.size m k, h.scale m k, (Member.le_degree k 1).trans w⟩⟩

theorem hasDrop (hc : HasClusters S) (tower : HasTower S) : HasDrop S := by
  classical
  obtain ⟨C, hc⟩ := hc
  refine ⟨(4 * C + 2) * (2 * C + 9) + 1, fun j => tendsto_natCast_atTop_atTop.eventually (p := fun K : ℝ => _ ∧ 100 ≤ K ∧ 4 * C ≤ K ∧ _)
    ((tower (3 * j + (4 * C + 2) * (2 * C + 8))).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((isLittleO_log_id_atTop.const_mul_left ((4 * j + (4 * C + 2) * (2 * C + 13) : ℕ) : ℝ)).bound one_half_pos)))) |>.mono ?_⟩
  rintro K ⟨tower, hhundredLe, KC, lg⟩ k _ _ T z - n x _ _ _ ν Λ n0 ⟨E, E', A, A', U, V, g, r, hE, hE', nr, c, o, o', rfl, rfl, rfl⟩ wt ν1 hΛ lo hi
  have K1 : (1 : ℝ) ≤ K := by linarith
  have Λ1 := ν1.trans hΛ.1
  have deg := (Member.degree_le_total _ 1).trans ((Member.total_le_weight _).trans wt)
  obtain ⟨N, card, hN, up⟩ := tower _ _ _ ν (by positivity) deg ⟨one_le_pow₀ K1, le_rfl⟩ (by positivity)
  obtain ⟨h⟩ := hc (K ^ (4 * j + (4 * C + 2) * (2 * C + 13))) ((Nat.le_self_pow (by positivity) _).trans' (by norm_cast at hhundredLe; omega))
    (1 / ((K : ℝ) ^ (4 * C + 2)) ^ 2) ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ (one_le_pow₀ K1)) (by positivity)⟩
  obtain ⟨α, _, P, m, u, d, e⟩ := exists_layout S.countable (Sum.elim (fun i : Option (Fin n) => i.elim E' fun _ => E) (cond · x N))
  have d' := d.comp_of_injective Sum.inl_injective
  obtain ⟨q, eI, eB⟩ := exists_perm_ideal P m (r := r) d' c o o' (fun _ => by rw [e]; exact hE.eq) (by rw [e]; exact hE'.eq)
  obtain ⟨s, es, val⟩ : ∃ s, s = univ.biUnion (fun i => u (.inl i)) ∧ s.val = univ.val.bind fun i => (u (.inl i)).val :=
    ⟨_, disjiUnion_eq_biUnion _ _ (d'.set_pairwise _), rfl⟩
  have ds (b) : Disjoint (u (.inr b)) s := by rw [es, disjoint_biUnion_right]; exact fun _ _ => d (by simp)
  let t := disjUnion _ s (ds true)
  have et : t.val.map m = x + (n • E + E') := by
    rw [disjUnion_val, Multiset.map_add, val, Multiset.map_bind, Multiset.bind, Multiset.join, sum_map_val]; simp [e, add_comm]
  rw [← le_div_iff₀ (by positivity)] at lo
  simp only [Member.degree_add, Member.degree_nsmul] at deg
  have p := Member.degree_nonneg (i := 1)
  have main := (h.rawHull_le P m z r _ t Λ1).trans (h.numbers (W := K ^ j) (τ := K ^ (3 * j + (4 * C + 2) * (2 * C + 8))) (N := u (.inr false)) P hhundredLe KC (pow_le_pow_right₀ K1 (by simp))
    (by rw [pow_add, pow_mul, mul_comm]; gcongr; nlinarith) (one_le_pow₀ K1) (by ring) (by push_cast; ring)
    (by rw [Nat.cast_pow, log_pow]; have := (le_abs_self _).trans lg; rw [id, Real.norm_natCast] at this; linarith) n0 nr d'
    (fun i a k => mem_disjUnion.2 (.inr (es ▸ mem_biUnion.2 ⟨i, mem_univ _, k⟩))) (by simpa [t] using ⟨d (by simp), (ds _).symm⟩) (et ▸ wt)
    (fun _ => by rw [e]; exact hE.mild (le_of_mul_le_mul_left (a := (n : ℝ)) (by linarith [p x, p E']) (by positivity)))
    (by rw [e]; exact hE'.mild (by linarith [p x, mul_nonneg n.cast_nonneg (p E)])) (by rwa [e]) (by rwa [e]) ν1 hΛ
    (by rw [et, e, Sum.elim_inr, Bool.cond_false]; linarith) (et ▸ hi))
  have split : (P.ker t fun a => S.member (m a)) = (P.ker (u (.inr true)) fun a => S.member (m a)) ⊔ univ.sup fun i => P.ker (u (.inl i)) fun a => S.member (m a) := by
    simp only [t, disjUnion_eq_union, Layout.ker, sup_union]; rw [es, sup_biUnion]
  have off (i) : On (P.support (u (.inr true)))ᶜ (P.ker (u (.inl i)) fun a => S.member (m a)) := On.compl (P.on_ker (fun _ => S.on_member _) _) (P.disjoint_support (d (by simp)))
  have oX := P.on_ker (fun a => S.on_member (m a)) (u (.inr true))
  have oI : On (P.support (u (.inr true)))ᶜ (ballIdeal r fun i => P.ker (u (.inl i)) fun a => S.member (m a)) := Class.sup _ (Class.atLeast _ fun _ _ => off _) (off _)
  have oB := Class.finsetSup (s := univ) _ fun i _ => off i
  have eX := P.sys_ker m (u (.inr true))
  have rank := P.rk_ker (fun a => S.on_member (m a)) (by simp) t
  rw [split] at main rank
  rw [e, Sum.elim_inr, Bool.cond_true] at eX
  rw [← eI, ← eB, ← eX]
  generalize ballIdeal (L := Ω) r _ = I at *
  generalize (univ.sup fun i => P.ker (u (.inl i)) fun a => S.member (m a)) = B at *
  generalize P.ker (L := Ω) (u (.inr true)) _ = X at *
  rw [(On.indep_compl oX oB).rk_sup, sub_right_inj] at rank
  rw [et, ← div_le_iff₀' (by positivity), ← rank, le_sub_iff_add_le] at main
  refine main.trans' (add_le_add ?_ (le_of_eq (by ring)))
  have mul := sys_mul (Class.top _) ((S.moving z).on oX) ((Fun.const k).on (z.on oI)) ((S.moving z).on oB)
  simp only [SitedFieldEmbedding.map_perm, sys_perm, SitedFieldEmbedding.sysMap_sys, Lax.map_top, Emb.rk_eq, T.const_eq]
  rw [Sys.hull_eq_div, Sys.rank_mul, mul, Sys.raw_sys_eq_unnormalisedHull, top_inf_eq, Sys.rank_sys ⊤, excess_of_ge₂ le_top]
  have := sub_nonneg.2 (rk_le_one X); have := sub_nonneg.2 (rk_le_one B)
  have := Sys.raw_sys_eq_unnormalisedHull (Fun.const k (z I)) (S.moving z (X ⊔ B)) (Fun.const k).range Λ ▸ Sys.unnormalised_nonneg (by positivity)
  refine (mul_le_of_le_one_left (by positivity) (div_self_le_one (sys (Fun.const k (z I)) (S.moving z B)).rank)).trans' (le_of_eq ?_)
  simp [div_eq_mul_inv]; ring

end RankTwoForms.Mass
