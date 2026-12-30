import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankInOneField
import Gln.GaussianModel.MaassForms.Variety.Hull.Map
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Flags

namespace RankTwoForms.Hybrid.Transfer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Maass.Petridis Maass.Hulls Lin.Sub

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {k F : SubField Ω} {k' : SubField Ω'} {N A B P J X : Ω.Sub Unit} {S U : Set Site}
  {t τ μ L : ℝ} {T K Q R M : Sys Ω}

theorem grow (r : k.Rich) (s : S.Countable) (u : U.Countable) (d : Disjoint S U) (a : On S A) (p : On U P) (b : On U B) (j : On (S ∪ U) J) (kp : k P) (x : On S X)
    (h : IsMaximiser (IsAdmissibleSubspace k U N) (scaledRankSubExcess (τ * exc P B) P J) X) (o : k M.source) (t0 : 0 ≤ τ) (m0 : 0 ≤ μ) :
    (sys X A * M * sys P B).raw k (τ * μ) ≤ (sys (X ⊓ P ⊓ J) (A ⊔ B) * M).raw k (τ * μ) + τ * exc P B * (sys X A * M).raw k μ := by
  have l := mul_nonneg t0 m0
  obtain ⟨Y, y, best, -⟩ := Sys.exists_minimiser (Sys.source_mem_mul (Sys.source_mem_sys (A := A).2 h.mem.1) o) m0
  obtain ⟨M, C, W, -, w, m, c, rfl⟩ := M.exists_off (s.union u)
  rw [best, sys_mul (S := S ∪ U) (N := X ⊓ P ⊓ J) (A := A ⊔ B) (by sites) (by sites) (On.compl m w) (On.compl c w)]
  clear best
  rw [sys_mul (N' := M) (A' := C) x a (by sites) (by sites)] at y ⊢
  have xm : On Uᶜ (X ⊓ M) := by sites
  have ac : On Uᶜ (A ⊔ C) := by sites
  obtain ⟨Y, ky, le, oy, rfl⟩ := exists_sub_off y u xm ac
  simp only [sys_mul_of_disjoint disjoint_compl_left xm ac p b, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, Sys.size_sys]
  have h₁ := petridis r s u p j x h (Sys.source_mem_sys.1 o) (On.compl m w) ⟨ky, oy, le⟩
  have h₂ := rawHull_le_add_excess (k := k) l (X ⊓ M ⊓ P) (Y ⊓ P ⊔ X ⊓ P ⊓ J ⊓ M) (A ⊔ C ⊔ B)
  have h₃ := unnormalisedHull_sup_le (k := k) l (Y ⊓ P) (X ⊓ P ⊓ J ⊓ M) (A ⊔ C ⊔ B)
  have h₄ := unnormalisedHull_le_mul (A := A ⊔ C ⊔ B) (k.inf ky kp) l
  rw [excess_inf_sup_of_on_compl₂ oy ac (by rwa [compl_compl]) (by rwa [compl_compl])] at h₄
  have e : exc (X ⊓ M ⊓ P) (Y ⊓ P ⊔ X ⊓ P ⊓ J ⊓ M) = exc (X ⊓ M ⊓ P) (J ⊔ Y ⊓ P) := by
    rw [show X ⊓ P ⊓ J ⊓ M = J ⊓ (X ⊓ M ⊓ P) by ac_rfl, ← sup_inf_assoc_of_le _ (inf_le_inf_right P le), inf_comm (_ ⊔ J), excess_self_inf₃, sup_comm]
  rw [sup_right_comm A B]
  linarith

omit [Complete Ω] in
theorem petridisFunctional_eq (p : On U P) (x : On Uᶜ X) : scaledRankSubExcess t P J X = (t - rk P) * rk X + rk (X ⊓ (P ⊓ J)) := by
  rw [scaledRankSubExcess, excess_eq_rank_sub_rank_inf₂, (On.indep_compl p x).symm.rk_inf, inf_assoc]; ring

variable (σ : PartialFieldEmb F Ω') (le : k ≤ F) (into : ∀ K : Ω.Sub Unit, k K → k' (σ K))
include le into

theorem best_map (n : k N) (p : k P) (j : k J) (o : On U P) (o' : On Uᶜ N) (h : IsMaximiser (IsAdmissibleSubspace k U N) (scaledRankSubExcess t P J) X) :
    IsMaximiser (IsAdmissibleSubspace k' U (σ N)) (scaledRankSubExcess t (σ P) (σ J)) (σ X) := by
  have x := le h.mem.1
  refine ⟨⟨into _ h.mem.1, σ.toPPoint.on x h.mem.2.1, σ.toPPoint.mono x (le n) h.mem.2.2⟩, fun Y y => ?_⟩
  let e := (σ.restrict le).toSitedFieldEmbedding
  have i := Shadow.lawSupportedIn_ind Y
  obtain ⟨sh, off⟩ := shadowOver_spec (U := Uᶜ) e i fun s => by rw [Flag.ind_apply]; split_ifs; exacts [Class.top _, y.2.1, Class.bot _]
  have eq := Algebraicity₂.DeFinettiTheory.meanOn_eq_integral (lawSupportedIn_shadowOver e i) zero_le_one
  have mean := (mean_shadowOver e i).trans (Flag.mean_ind _)
  generalize shadowOver e (Flag.ind Y) = E at sh off eq mean
  have int (Z) : IntervalIntegrable (fun s => rk (E s ⊓ Z)) MeasureTheory.volume 0 1 := Antitone.intervalIntegrable fun _ _ h => rk_mono (inf_le_inf_right _ (E.antitone h))
  have rises (Z) : rk (Y ⊓ σ (k.incl Z)) ≤ E.meanOn Z := (Flag.meanOn_ind ..).ge.trans ((sh.le (e.range_self Z)).trans_eq ((Flag.Map.isEmb_ofEmb e.toEmb).meanOn ..))
  obtain ⟨N, rfl⟩ := k.exists_incl n
  obtain ⟨Z, z⟩ := k.exists_incl (k.inf p j)
  have h₁ : E.meanOn N = rk Y := le_antisymm (by
    rw [← mean, ← E.meanOn_top, eq, eq]
    exact intervalIntegral.integral_mono zero_le_one (int _) (int _) fun _ => rk_mono (by simp)) (by simpa [y.2.2] using rises N)
  have h₂ := rises (N ⊓ Z)
  have h₃ := intervalIntegral.integral_mono (g := fun _ => scaledRankSubExcess t P J X) zero_le_one (((int N).const_mul (t - rk P)).add (int (N ⊓ Z))) intervalIntegrable_const fun s => by
    have a : On Uᶜ (k.incl (E s) ⊓ k.incl N) := Class.inf _ (k.incl.on (off s)) o'
    refine le_of_eq_of_le ?_ (h.le ⟨k.inf (k.incl_mem _) n, a, inf_le_right⟩)
    simp only [petridisFunctional_eq o a]; simp only [← z, ← Hom.map_inf, Emb.rk_eq, inf_assoc]
  rw [intervalIntegral.integral_add ((int _).const_mul _) (int _), intervalIntegral.integral_const_mul, ← eq, ← eq, h₁] at h₃
  rw [Hom.map_inf, z, σ.map_inf (le n) (le (k.inf p j)), ← inf_assoc, inf_of_le_left y.2.2, σ.map_inf (le p) (le j)] at h₂
  rw [petridisFunctional_eq (P := σ P) (σ.toPPoint.on (le p) o) y.2.1, scaledRankSubExcess, ← σ.map_inf x (le p), σ.rk_eq x, σ.rk_eq (le p), σ.exc_apply_apply (F.inf x (le p)) (le j)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, scaledRankSubExcess] at h₃
  linarith

omit [Complete Ω] [Complete Ω'] in
theorem isSub_map (h : K.IsSub k T) (o : T.Over k F) : (K.map σ.toPPoint).IsSub k' (T.map σ.toPPoint) ∧ (K.map σ.toPPoint).rank = K.rank := by
  obtain ⟨C, N, A, c, l, rfl, rfl⟩ := h
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 o
  rw [Sys.map_sys _ (le c) a, Sys.map_sys _ (le n) a, Sys.rank_sys, Sys.rank_sys]
  exact ⟨Sys.isSub_sys (into _ c) (σ.toPPoint.mono (le c) (le n) l) _, σ.exc_apply_apply (le c) a⟩

theorem exists_grow (r : k'.Rich) (o : T.Over k F) (v : R.Over k F) (h : K.IsSub k (T * R)) (t0 : 0 ≤ τ) :
    ∃ X J : Sys Ω, X.IsSub k T ∧ J.IsSub k K ∧ J.rank ≤ X.rank * R.rank ∧ τ * R.rank * (T.size - X.size) ≤ (T * R).size - K.size ∧
      ∀ {M : Sys Ω'} {μ}, k' M.source → 0 ≤ μ → (X.map σ.toPPoint * M * R.map σ.toPPoint).raw k' (τ * μ) ≤
        (J.map σ.toPPoint * M).raw k' (τ * μ) + τ * R.rank * (X.map σ.toPPoint * M).raw k' μ := by
  obtain ⟨P, B, N, A, U, u, p, b, n, a, rfl, rfl⟩ := Sys.exists_pair R T
  obtain ⟨kn, fa, -⟩ := Sys.over_sys.1 o
  obtain ⟨kp, fb, -⟩ := Sys.over_sys.1 v
  rw [sys_mul_of_disjoint disjoint_compl_left n a p b] at h ⊢
  obtain ⟨J, kj, sub, rfl⟩ := Sys.isSub_sys_iff.1 h
  obtain ⟨W, w, n₁, a₁, j₁⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on J)))
  have s : (W ∩ Uᶜ).Countable := w.mono Set.inter_subset_left
  have d : Disjoint (W ∩ Uᶜ) U := disjoint_compl_left.mono_left Set.inter_subset_right
  have j : On (W ∩ Uᶜ ∪ U) J := On.mono j₁ (by grind)
  obtain ⟨X, x, m⟩ := exists_best k s u (On.inter n₁ n) p j (τ * exc P B)
  obtain ⟨kx, ox, lx⟩ := m.mem
  have kk := k.inf (k.inf kx kp) kj
  refine ⟨_, _, Sys.isSub_sys kx lx _, Sys.isSub_sys kk inf_le_right _, ?_, ?_, fun c l => ?_⟩
  · simp only [Sys.rank_sys]
    rw [← excess_inf_sup_of_on_compl₂ ox a (by rwa [compl_compl]) (by rwa [compl_compl])]
    exact excess_mono₃ inf_le_left le_rfl
  · have := m.le (Y := N) ⟨kn, n, le_rfl⟩
    simp only [scaledRankSubExcess, Sys.size_sys, Sys.rank_sys, excess_of_ge₂ sub] at this ⊢
    linarith [exc_nonneg (X ⊓ P) J]
  have on' {S} {Z : Ω.Sub Unit} (z : F Z) (o : On S Z) : On S (σ Z) := σ.toPPoint.on z o
  have e {N A} (n : F N) (a : F A) : (sys N A).map σ.toPPoint = sys (σ N) (σ A) := Sys.map_sys _ n a
  rw [e (le kx) fa, e (le kp) fb, e (le kk) (Class.sup _ fa fb), σ.map_sup fa fb, σ.map_inf (le (k.inf kx kp)) (le kj), σ.map_inf (le kx) (le kp), Sys.rank_sys, ← σ.exc_apply_apply (le kp) fb]
  exact grow r s u d (on' fa (On.inter a₁ a)) (on' (le kp) p) (on' fb b) (on' (le kj) j) (into _ kp) (on' (le kx) x)
    (best_map σ le into kn kp kj p n (by rwa [σ.exc_apply_apply (le kp) fb])) c t0 l

omit [Complete Ω'] in
theorem exists_widen (o : R.Over k F) (h : Q.IsSub k R) (l : 0 ≤ L) : ∃ (K : Sys Ω) (z : ℝ), K.IsSub k R ∧ Q.IsSub k K ∧
    R.size - K.size ≤ R.raw k (2 * L) - Q.raw k (2 * L) ∧ z * L ≤ R.raw k (2 * L) - R.raw k L ∧
      ∀ {M : Sys Ω'} {Λ}, k' M.source → 0 ≤ Λ → (K.map σ.toPPoint * M).raw k' Λ ≤ (Q.map σ.toPPoint * M).raw k' Λ + Λ * (z * M.rank) := by
  obtain ⟨C, N, A, c, sub, rfl, rfl⟩ := h
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 o
  have l2 : 0 ≤ 2 * L := by positivity
  obtain ⟨_, s, e, -, slope⟩ := Sys.exists_minimiser o.source l2
  obtain ⟨J, j, lj, rfl⟩ := Sys.isSub_sys_iff.1 s
  have kk : k (C ⊔ J) := Class.sup _ c j
  refine ⟨_, (sys J A).rank, Sys.isSub_sys kk (sup_le sub lj) _, Sys.isSub_sys c le_sup_left _, ?_, by linarith [slope L l], fun {M Λ} m p => ?_⟩
  · have := rawHull_le (N := C) (A := A) l2 j
    rw [exc] at this
    simp only [e, Sys.size_sys, Sys.rank_sys]
    rw [Sys.raw_sys_eq_unnormalisedHull]
    linarith
  have e {N} (n : k N) : (sys N A).map σ.toPPoint = sys (σ N) (σ A) := Sys.map_sys _ (le n) a
  obtain ⟨P, B, S, oc, oj, oa, -, op, ob, rfl⟩ := M.exists_apart₄ (σ C) (σ J) (σ A) ⊥
  rw [e kk, e c, σ.map_sup (le c) (le j), sys_mul (Class.sup _ oc oj) oa op ob, sys_mul oc oa op ob, (On.indep_compl oc op).sup_inf (On.indep_compl oj op)]
  simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys]
  grw [unnormalisedHull_sup_le p, unnormalisedHull_le_mul (k'.inf (into _ j) (Sys.source_mem_sys.1 m)) p, excess_inf_sup_of_on_compl₂ oj oa op ob, σ.exc_apply_apply (le j) a]

theorem exists_share {M : Sys Ω'} {b b' q : ℝ} (r : k'.Rich) (o : T.Over k F) (v : R.Over k F) (h : Q.IsSub k (T * R)) (oq : Q.Over k F) (m : M.Over k' ⊤)
    (t0 : 0 ≤ τ) (l : 0 ≤ L) (b0 : 0 ≤ b) (b₁ : 0 ≤ b') (b₂ : b' ≤ μ) (q₁ : 0 ≤ q) (q₂ : q ≤ τ * μ) :
    letI ρ := Q.rank / (T * R).rank; letI H (X : Sys Ω) := (X.map σ.toPPoint * M).hull k'
    ∃ s z, τ * (T.hull k b - b * s) ≤ (T * R).hull k (2 * L) - ρ * Q.hull k (2 * L) ∧ z * L ≤ (T * R).hull k (2 * L) - (T * R).hull k L ∧
      s * (H R (τ * μ) - q - τ * b') ≤ ρ * (H Q (τ * μ) - H Q q) + τ * μ * z + τ * (H T μ - H T b') := by
  obtain ⟨K, z, kr, qk, corank, slope, few⟩ := exists_widen σ le into (o.mul v) h l
  obtain ⟨X, J, xt, jk, rank, size, grow⟩ := exists_grow σ le into r o v kr t0
  have ok := kr.over (o.mul v) (oq.pos.trans_le qk.rank_le)
  have om {X : Sys Ω} (x : X.Over k F) : (X.map σ.toPPoint).Over k' ⊤ := x.map σ le into fun _ _ => trivial
  obtain ⟨xt', rx⟩ := isSub_map σ le into xt o
  obtain ⟨jk', rj⟩ := isSub_map σ le into jk ok
  have p := o.pos; have p' := v.pos; have p'' := m.pos
  refine ⟨X.rank / T.rank, z / (T * R).rank, ?_, ?_, ?_⟩ <;> simp only [Sys.hull_eq_div, Sys.rank_mul, Sys.rank_map σ le, o, v, oq] <;> have := oq.pos <;> field_simp
  · linear_combination corank + size + τ * R.rank * xt.cost_raw_le_size_sub_add_mul_rank b0
  · rwa [mul_comm L]
  have h₁ := Sys.unnormalizedHull_le_mul r ((om v).mul m).source xt'.source (q₁.trans q₂)
  have h₂ := Sys.raw_le_mul_rank (jk'.mul_right m.source).source q₁
  have h₃ := Sys.raw_le_mul_rank (xt'.mul_right m.source).source b₁
  rw [mul_comm _ (X.map _), mul_comm (R.map _), ← mul_assoc] at h₁
  simp only [Sys.rank_mul, rx, rj, mul_comm M] at h₁ h₂ h₃
  linear_combination h₁ + grow m.source (b₁.trans b₂) + (jk'.mul_right m.source).unnormalisedHull_sub_le ((om ok).mul m).source q₁ q₂ + h₂ + few m.source (q₁.trans q₂) +
    ((isSub_map σ le into qk ok).1.mul_right m.source).raw_le_raw q₁ + q * M.rank * rank + τ * R.rank * (h₃ + (xt'.mul_right m.source).unnormalisedHull_sub_le ((om o).mul m).source b₁ b₂)

end RankTwoForms.Hybrid.Transfer
