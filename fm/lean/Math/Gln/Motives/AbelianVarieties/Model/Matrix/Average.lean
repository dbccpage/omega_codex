import Gln.Motives.AbelianVarieties.Model.Matrix.SectionsAndSolutions
import Gln.Motives.AbelianVarieties.Model.Matrix.AverageStep
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta.Mx
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory
open GaussianFoundations (Lin Sheaves Places On Bdl Neutral rk exc ht)
open GaussianFoundations.Motives (Aut Loc redAt imAt HasTotalLengthLeCost)
open GaussianFoundations.Sheaf (sat sheaf height ideal Lies)

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Z : ModelOverPrimes.Zones L} {S : ModelOverPrimes.Sites Z.D}

section
open GaussianFoundations.Lin.Sub GaussianFoundations.Sheaf Avg
variable {T : Set GaussianFoundations.Site} {κ μ : Type} [Fintype κ] [Finite μ] (E : Eqns L T κ μ)

omit [Places L] in
theorem Eqns.tgt_le_comap (P : κ → L.Sub Unit) (j : κ × μ) : E.tgt P ≤ (P j.1).comap (.pull fun _ => j) := fun x h => by
  simp only [Eqns.tgt, mem_pi, mem_inf, mem_pow] at h
  simpa using (h j.1).2 j.2

omit [Places L] in
theorem Eqns.sheaf_tgt_le {P : κ → L.Sub Unit} (j : κ × μ) (b : Bdl (P j.1)) :
    sheaf (E.tgt P) ≤ (sheaf (P j.1)).comap (.pull fun _ => j) := by
  rw [← sheaf_comap _ b]; exact sheaf_mono (GaussianFoundations.Class.comap _ b) (E.tgt_le_comap P j)

omit [Places L] in
theorem Eqns.mul_gen_le {β : Type*} (A : Finset β) (V : β → L.Div) {u : ℝ} (hu : 0 ≤ u) {R Q : κ → L.Sub Unit} {U : β → κ → L.Sub Unit}
    (o : ∀ c, On Tᶜ (R c)) (b : ∀ c, Bdl (R c)) (b' : ∀ a ∈ A, ∀ c, Bdl (U a c)) (h : ∀ c, R c ≤ Q c ∨ core A V u (U · c) ≤ Q c) :
    u * (E.gen R - E.gen Q) ≤
      E.cost R + ∑ a ∈ A, GaussianFoundations.Sheaf.len (E.F ⊓ sheaf (E.tgt R)) (sheaf (E.tgt (U a)) ⊔ (ideal (V a)).pow (κ × μ)) := by
  have := Fintype.ofFinite μ
  set G : β → L.Sheaf (κ × μ) := fun a => sheaf (E.tgt (U a)) ⊔ (ideal (V a)).pow (κ × μ) with hG
  have sG a : sat (G a) = ⊤ := by simp [hG]
  have h1 := len_le_sum (A := A) (F := E.F ⊓ sheaf (E.tgt R)) sG
  rw [GaussianFoundations.Sheaf.len_eq] at h1
  have h2 : height (E.F ⊓ sheaf (E.tgt R)) ≤ E.cost R := by
    rw [Eqns.cost, ← E.ht_tgt o b, ← height_sheaf (E.bundle_tgt b)]; exact height_inf_le ..
  set F' := E.F ⊓ sheaf (E.tgt R) ⊓ A.inf G with hF
  have sF : sat F' = sat E.F ⊓ E.tgt R := by
    rw [hF, GaussianFoundations.Hom.map_inf, sat_finsetInf sG, inf_top_eq, GaussianFoundations.Hom.map_inf, sat_sheaf (E.bundle_tgt b)]
  have k (j : κ × μ) : ∃ K' K : L.Sheaf Unit, K' ≤ K ∧ Below K' K (-u) ∧ F'.map (.pull fun _ => j) ≤ K ∧ sat K' ≤ Q j.1 := by
    obtain l | l := h j.1
    · exact ⟨sheaf (R j.1), _, le_rfl, below_self _ _,
        map_le_iff.2 (inf_le_left.trans (inf_le_right.trans (E.sheaf_tgt_le j (b _)))), (sat_sheaf_le _).trans l⟩
    · refine ⟨_, marked A V (U · j.1), Step_le bot_le _, below_Step bot_le _, Finset.le_inf fun a m => map_le_iff.2 ?_, l⟩
      refine inf_le_right.trans ((Finset.inf_le m).trans (sup_le ((E.sheaf_tgt_le j (b' a m _)).trans (comap_mono _ le_sup_left)) ?_))
      refine le_trans (fun x i => ?_) (comap_mono _ le_sup_right)
      simpa using mem_pow.1 i j
  choose K' K l bl m sK using k
  have h3 := below_cut Finset.univ (fun j => .pull fun _ => j) l bl m F' inf_le_left le_rfl
  set F'' := F' ⊓ Finset.univ.inf fun j => (K' j).comap (.pull fun _ => j) with hF'
  have h4 : sat F'' ≤ sat E.F ⊓ E.tgt Q := by
    have a : sat F'' ≤ sat E.F := sat.mono (inf_le_left.trans (inf_le_left.trans inf_le_left))
    refine le_inf a fun x i => ?_
    have c (j) : x ∈ (Q j.1).comap (.pull fun _ : Unit => j) := by
      have : sat F'' ≤ sat ((K' j).comap (.pull fun _ => j)) := sat.mono (inf_le_right.trans (Finset.inf_le (Finset.mem_univ j)))
      rw [GaussianFoundations.Hom.map_comap] at this
      exact comap_mono _ (sK j) (this i)
    simp only [Eqns.tgt, mem_pi, mem_inf, mem_pow]
    exact fun c' => ⟨mem_right.1 (E.sat_le (a i)) c', fun n => by simpa using c (c', n)⟩
  have h5 := mul_le_mul_of_nonneg_left (GaussianFoundations.rk_mono h4) hu
  rw [sF] at h3
  simp only [Eqns.gen, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
  linarith [height_nonneg F'']

theorem Eqns.excess_le_loc_sub_loc (v : L.Place) (a : ℝ) {R U : κ → L.Sub Unit} (b : ∀ c, Bdl (R c)) (b' : ∀ c, Bdl (U c)) (l : U ≤ R)
    (K : L.Sheaf (κ × μ)) : exc (imAt v a (E.F ⊓ sheaf (E.tgt R))) (imAt v a (sheaf (E.tgt U) ⊔ K)) ≤ E.loc v a R - E.loc v a U := by
  have := excess_le_excess_sub_excess (f := imAt v a E.F) ((redAt v a).mono (E.tgt_mono l))
    (((imAt v a).inf_le E.F (sheaf (E.tgt R))).trans_eq (by rw [GaussianFoundations.Motives.imAt_sheaf v a (E.bundle_tgt b)]))
    ((GaussianFoundations.Motives.imAt_sheaf v a (E.bundle_tgt b')).ge.trans ((imAt v a).mono (le_sup_left (b := K))))
  simp only [Eqns.loc]; linarith

end

theorem Eqns.average {𝒲 : HeightedPlaceSystem} (I : 𝒲.In S) {T : Set GaussianFoundations.Site} (d : Disjoint T I.sites) {κ μ Ω : Type} [Fintype κ] [Finite μ]
    [Finite Ω] [Nonempty Ω] (E : Eqns L T κ μ) {H s δ ε q t : ℝ} (w : Weight) (P : 𝒲.L Ω → κ → 𝒲.L Ω) (X : AlgebraicPrime → 𝒲.L Ω)
    (shape : ∀ c, (∀ Y, P Y c = P ⊤ c) ∨ ∃ e : Ω ≃ Ω, ∀ Y, P Y c = 𝒲.map e Y) (fin : ∀ c, 𝒲.ht (P ⊤ c) ≠ ⊤)
    (cost : E.cost (fun c => I.sub (P ⊤ c)) ≤ H) (hs : 0 < s) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (ht : 0 < t) (lt : t < 1)
    (loc : AlgebraicPrime.LocConst X) (hX : ∀ v, w.d v ≠ 0 → GaussianFoundations.rk (X v) ≤ q ∧ 𝒲.ht (X v) ≠ ⊤)
    {bad : Set 𝒲.Place} (small : 𝒲.weighted w bad ≤ .ofReal ε) (most : ∀ ω ∉ bad, 0 < w.d (𝒲.pri ω) →
      E.loc (I.site ω).v (s * w.d (𝒲.pri ω) * (I.site ω).ord) (fun c => I.sub (P ⊤ c)) ≤
        E.loc (I.site ω).v (s * w.d (𝒲.pri ω) * (I.site ω).ord) (fun c => I.sub (P (X (𝒲.pri ω)) c)) + δ) :
    ∃ Q : 𝒲.L Ω, GaussianFoundations.rk Q ≤ q / t ∧ 𝒲.ht Q ≤ .ofReal (4 * s) ∧ E.gen (fun c => I.sub (P ⊤ c)) ≤
      E.gen (fun c => I.sub (P Q c)) + 4 * (δ + ε * E.r + H / s) / (1 - t) := by
  classical
  obtain ⟨N, hN⟩ := w.simple.supp
  have fi : (X '' {v | w.d v ≠ 0}).Finite := (loc.finite_image N).subset (Set.image_mono fun v n => by_contra fun k => n (hN v k))
  let A := fi.toFinset
  have hA {Y} (m : Y ∈ A) : GaussianFoundations.rk Y ≤ q ∧ 𝒲.ht Y ≠ ⊤ := by
    obtain ⟨v, n, rfl⟩ := fi.mem_toFinset.1 m
    exact hX v n
  let f (Y : 𝒲.L Ω) (v : AlgebraicPrime) : ℝ := if X v = Y then s * w.d v else 0
  have sf Y : AlgebraicPrime.Simple (f Y) := ⟨loc.map₂ w.simple.loc fun x a => if x = Y then s * a else 0, N, fun v n => by simp [f, hN v n]⟩
  have pos v : 0 ≤ s * w.d v := mul_nonneg hs.le (w.nonneg v)
  have nf Y : 0 ≤ f Y := fun v => by
    simp only [f, Pi.zero_apply]
    split_ifs
    exacts [pos v, le_rfl]
  let V (Y : 𝒲.L Ω) := Z.div (f Y)
  have pV Y : 0 ≤ V Y := Z.div_nonneg (sf Y) (nf Y)
  have dV : Pairwise fun a b => V a ⊓ V b = 0 := fun a b n => by
    simp only [V]
    rw [← Z.div_inf (sf a) (sf b), ← Z.div_zero]
    congr 1
    ext v
    by_cases i : X v = a
    · have j : X v ≠ b := i ▸ n
      simp only [Pi.inf_apply, f, ite_eq_left i, ite_eq_right j, Pi.zero_apply]
      exact min_eq_right (pos v)
    · simp only [Pi.inf_apply, Pi.zero_apply]
      rw [show f a v = 0 from ite_eq_right i]
      exact min_eq_left (nf b v)
  have eV : ∑ a ∈ A, GaussianFoundations.ddeg (V a) = s := by
    simp only [V, Z.divisorDegree_div (sf _)]
    rw [← integral_finsetSum _ fun a _ => (sf a).integrable]
    have e v : ∑ a ∈ A, f a v = s * w.d v := by
      simp only [f, Finset.sum_ite_eq]
      split_ifs with m
      · rfl
      · rw [show w.d v = 0 from by_contra fun n => m (fi.mem_toFinset.2 ⟨v, n, rfl⟩), mul_zero]
    simp only [e]
    rw [integral_const_mul, w.total, mul_one]
  have bdl {Y : 𝒲.L Ω} (h : 𝒲.ht Y ≠ ⊤) : Bdl (I.sub Y) := GaussianFoundations.Flag.eheight_ne_top.1 (I.ht_eq Y ▸ h)
  have rk_sub (Y : 𝒲.L Ω) : rk (I.sub Y) = GaussianFoundations.rk Y := (I.embed Ω).rk_eq Y
  have t' : 0 < 1 - t := sub_pos.2 lt
  have hu : 0 < (1 - t) * s := mul_pos t' hs
  obtain ⟨Q, hQ⟩ := I.full Ω (Y := Avg.core A V ((1 - t) * s) ⇑(I.sub (Ω := Ω)))
    (fun σ τ e => by rw [← Avg.core_smul, ← Avg.core_smul, funext e])
    (fun τ T' _ o => by rw [← Avg.core_smul]; exact Avg.on_core _ _ _ o)
  refine ⟨Q, ?_, ?_, ?_⟩
  · have := Avg.rk_core_le ((1 - t) * s) pV dV (fun a m => bdl (hA m).2) (fun a m => (rk_sub a).trans_le (hA m).1) eV
    rw [← hQ, rk_sub] at this
    rw [le_div_iff₀ ht]
    exact le_of_mul_le_mul_left (by linarith) hs
  · rw [I.ht_eq, hQ, GaussianFoundations.Flag.eheight_le_iff (by positivity)]
    exact ⟨Avg.bundle_core .., (Avg.ht_core_le _ _ _ _ hu.le).trans (by nlinarith)⟩
  have sh c : (∀ Y, I.sub (P Y c) = I.sub (P ⊤ c)) ∨ ∃ τ : Aut L, ∀ Y, I.sub (P Y c) = τ • I.sub Y :=
    (shape c).imp (fun h Y => congrArg _ (h Y)) fun ⟨e, h⟩ => (I.iso e).imp fun τ k Y => (h Y).symm ▸ k.2 Y
  have b c : Bdl (I.sub (P ⊤ c)) := bdl (fin c)
  have b' a (m : a ∈ A) c : Bdl (I.sub (P a c)) := by
    obtain h | ⟨τ, h⟩ := sh c <;> rw [h]
    exacts [b c, (Aut.bundle_smul_iff₂ τ).2 (bdl (hA m).2)]
  have le a : (fun c => I.sub (P a c)) ≤ fun c => I.sub (P ⊤ c) := fun c => by
    obtain h | ⟨τ, h⟩ := sh c
    · exact (h a).le
    · simp only [h]
      exact (Aut.smul_le_smul τ).2 (GaussianFoundations.Flag.Map.mono _ le_top)
  have main := E.mul_gen_le A V hu.le (R := fun c => I.sub (P ⊤ c)) (Q := fun c => I.sub (P Q c)) (U := fun a c => I.sub (P a c))
    (fun c => GaussianFoundations.On.compl (I.on_sub _) d) b b' fun c => (sh c).imp (fun h => (h Q).ge) fun ⟨τ, h⟩ => by
      simp only [h]
      rw [Avg.core_smul, hQ]
  set F := E.F ⊓ sheaf (E.tgt fun c => I.sub (P ⊤ c)) with hF
  set G : 𝒲.L Ω → L.Sheaf (κ × μ) := fun a => sheaf (E.tgt fun c => I.sub (P a c)) ⊔ (ideal (V a)).pow (κ × μ) with hG
  have r0 : 0 ≤ E.r := (GaussianFoundations.rk_nonneg _).trans E.rk_le
  have sum : ∑ a ∈ A, GaussianFoundations.Sheaf.len F (G a) ≤ s * δ + ε * (s * E.r) := by
    let g (a : 𝒲.L Ω) (ω : ModelOverPrimes.Site S) : ENNReal :=
      .ofReal (f a ω.pri * exc (imAt ω.v (f a ω.pri * ω.ord) F) (imAt ω.v (f a ω.pri * ω.ord) (G a)))
    have k a := lintegral_excess_eq_length S (sf a) (nf a) F (G := G a) le_sup_right
    have mg a : Measurable (g a) := (k a).1.ennreal_ofReal
    have mp : MeasurePreserving 𝒲.pri := funext I.prime_site ▸ ModelOverPrimes.Site.measurePreserving_underlyingPrime.comp I.law_site
    have md : Measurable fun v => ENNReal.ofReal (w.d v) := w.simple.loc.measurable.ennreal_ofReal
    have key (ω : 𝒲.Place) {c : ℝ} (h : 0 < w.d (𝒲.pri ω) →
        E.loc (I.site ω).v (s * w.d (𝒲.pri ω) * (I.site ω).ord) (fun c => I.sub (P ⊤ c)) ≤
          E.loc (I.site ω).v (s * w.d (𝒲.pri ω) * (I.site ω).ord) (fun c => I.sub (P (X (𝒲.pri ω)) c)) + c) :
        ∑ a ∈ A, g a (I.site ω) ≤ .ofReal (w.d (𝒲.pri ω)) * .ofReal (s * c) := by
      obtain z | p := (w.nonneg (𝒲.pri ω)).eq_or_lt
      · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le bot_le
        have : f a (I.site ω).pri = 0 := by simp [f, ← I.prime_site, ← z]
        simp only [g]
        rw [mul_eq_zero_of_left this, ENNReal.ofReal_zero]
      have m : X (𝒲.pri ω) ∈ A := fi.mem_toFinset.2 ⟨_, p.ne', rfl⟩
      rw [Finset.sum_eq_single_of_mem _ m fun a _ n => ?_]
      · have e : f (X (𝒲.pri ω)) (I.site ω).pri = s * w.d (𝒲.pri ω) := by simp [f, ← I.prime_site]
        have x := E.excess_le_loc_sub_loc (I.site ω).v (f (X (𝒲.pri ω)) (I.site ω).pri * (I.site ω).ord) b (b' _ m) (le _)
          ((ideal (V (X (𝒲.pri ω)))).pow (κ × μ))
        rw [← ENNReal.ofReal_mul p.le]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left x (nf _ _)).trans ?_)
        rw [e, mul_left_comm, ← mul_assoc s]
        exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (h p)) (pos _)
      · have : f a (I.site ω).pri = 0 := ite_eq_right (I.prime_site ω ▸ n.symm)
        simp only [g]
        rw [mul_eq_zero_of_left this, ENNReal.ofReal_zero]
    have := Avg.lintegral_le (md.comp mp.measurable) (g := fun ω => ∑ a ∈ A, g a (I.site ω))
      ((mp.lintegral_comp md).trans (by
        rw [← ofReal_integral_eq_lintegral_ofReal w.simple.integrable (.of_forall w.nonneg), w.total, ENNReal.ofReal_one]))
      small (fun ω => key ω (c := E.r) fun _ => (E.loc_mem ..).2.trans (le_add_of_nonneg_left (E.loc_mem ..).1))
      fun ω n => key ω (most ω n)
    rw [lintegral_finsetSum _ (f := fun a ω => g a (I.site ω)) fun a _ => (mg a).comp I.law_site.measurable,
      Finset.sum_congr rfl fun a _ => (I.law_site.lintegral_comp (mg a)).trans (k a).2,
      ← ENNReal.ofReal_sum_of_nonneg fun a _ => GaussianFoundations.Sheaf.len_nonneg (by simp [hG]), ← ENNReal.ofReal_mul hε,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this
  have c0 : 0 ≤ H := le_trans (add_nonneg (GaussianFoundations.Sheaf.height_nonneg _) (Finset.sum_nonneg fun c _ =>
    mul_nonneg (GaussianFoundations.rk_nonneg _) (GaussianFoundations.Degrees.ht_nonneg (b c)))) cost
  rw [← sub_le_iff_le_add', le_div_iff₀ t']
  refine le_of_mul_le_mul_left ?_ hs
  have e : s * (4 * (δ + ε * E.r + H / s)) = 4 * (s * δ + ε * (s * E.r) + H) := by field_simp
  have p : 0 ≤ s * δ + ε * (s * E.r) := by positivity
  rw [e]
  linarith

end ShtukaTheory.Theta.Mx
