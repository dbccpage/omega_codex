import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.ProductOfQuotients
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Taylor
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra

noncomputable section
namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset
open Cover (on_oper)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S : Set Site} {Y : F.Sub ι} {U V : F.Sub κ} {E : SubField F}

theorem exists_near_of_tens (p : E.HasPackings) {X} (x : E X) (i : Indep V Y) {γ : ℝ} (h : dist X (V.tens Y) < γ * rk V) : ∃ U, E U ∧ dist Y U < γ := by
  have : Nonempty κ := by
    by_contra! n
    simp [(rk_nonneg V).antisymm' (by simpa using rk_le_card V), dist_nonneg.not_gt] at h
  obtain ⟨R, r, oX, oV, oY⟩ := Site.exists_large ((eventually_on X).and ((eventually_on V).and (eventually_on Y)))
  obtain ⟨Φ, q, m⟩ := p κ
  obtain ⟨g, o⟩ := exists_on_compl r Φ
  replace q := q.perm g; replace m := E.perm_mem g m
  generalize perm g Φ = Φ at *
  have e : Y.tens V = (V.tens Y).reindex (.prodComm ..) := by ext; simp [and_comm]
  refine E.cancel (C := pack (packAlong ι Φ) (X.reindex (.prodComm ..))) (E := pack Φ V) ?_ (E.pack (E.packAlong m) (E.reindex x)) ?_
  · have : Indep Y Φ := by sites
    have := i.symm
    unfold pack; indep
  rw [← q.pack_tens (by sites), (q.along ι).dist_pack (Indep.base (by sites)) (Indep.base (by sites)), q.rk_base, q.rk_pack (by sites), e, ← mul_div_assoc]
  exact div_lt_div_of_pos_right ((dist_comap_le ..).trans_lt h) (Nat.cast_pos.2 Nat.card_pos)

theorem sum_dist_graded_le {V : ℕ → F.Sub κ} {n : ℕ} (a : Antitone V) (t : V 0 = ⊤) (b : V n = ⊥) (X Γ Y : F.Sub κ) :
    ∑ i ∈ range n, dist (X ⊓ V i ⊔ V (i + 1)) (Y ⊓ V i ⊔ V (i + 1)) ≤ 2 * (exc X Γ + ∑ i ∈ range n, exc (Γ ⊓ V i) (V (i + 1) ⊔ Y)) + rk Y - rk X := by
  have s (X : F.Sub κ) : ∑ i ∈ range n, rk (X ⊓ V i ⊔ V (i + 1)) = rk X + ∑ i ∈ range n, rk (V (i + 1)) := by
    have := sum_range_sub' (fun i => rk (X ⊓ V i)) n
    rw [t, b, inf_top_eq, inf_bot_eq, rk_bot, sub_zero] at this
    rw [← this, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by have := rk_sup_add_inf (X ⊓ V i) (V (i + 1)); rw [inf_assoc, inf_of_le_right (a i.le_succ)] at this; linarith
  have l (i) : exc (X ⊓ V i ⊔ V (i + 1)) (Y ⊓ V i ⊔ V (i + 1)) ≤ rk ((X ⊔ Γ) ⊓ V i ⊔ V (i + 1)) - rk (Γ ⊓ V i ⊔ V (i + 1)) + exc (Γ ⊓ V i) (V (i + 1) ⊔ Y) := by
    refine (excess_triangle₄ _ (Γ ⊓ V i ⊔ V (i + 1)) _).trans (add_le_add ?_ ?_)
    · rw [← excess_of_ge₂ (by gcongr; exact le_sup_right)]; gcongr; exact le_sup_left
    · refine le_trans (le_of_eq ?_) ((excess_sup_right_le _ _ (V (i + 1))).trans (excess_inf_right_le (Γ ⊓ V i) (V (i + 1) ⊔ Y) (V i)))
      rw [inf_right_idem, sup_inf_assoc_of_le _ (a i.le_succ), sup_comm (V _), sup_right_idem]
  have := sum_le_sum fun i (_ : i ∈ range n) => l i
  simp only [dist_eq_two_mul_excess, sum_add_distrib, sum_sub_distrib, ← mul_sum, s] at this ⊢
  rw [exc]; linarith

variable {𝒜 : Polys τ F} {v : ℕ} {α : Qbar} {w s ε : ℝ}

private theorem on_kernel : On 𝒜.sites (𝒜.kernel κ w α s) := Cover.on_kernel 𝒜

theorem kernel_anti : Antitone (𝒜.kernel κ w α) := fun s t l x m =>
  ⟨m.1, Lin.Map.mem_preimage.2 (by rw [← 𝒜.cut_jet (.adm α) l, Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 m.2)]; simp)⟩

theorem kernel_eq_bot (p : 0 ≤ s) (l : s ≤ Nat.card κ) : 𝒜.kernel κ s α s = ⊥ := rk_eq_zero.1 (by rw [𝒜.rk_kernel (.adm α) p le_rfl l, sub_self])

theorem mem_kernel_add (p : 0 ≤ s) (q : 0 ≤ ε) (l : s + ε ≤ v) {x} (m : x ∈ 𝒜.kernel (Fin v) v α s)
    (h : 𝒜.quo (Fin v) ((Width.N τ).root α s) x ∈ 𝒜.kernel (Fin v) v α ε) : x ∈ 𝒜.kernel (Fin v) v α (s + ε) := by
  have a : IsMonic Adm (.N τ) ((Width.N τ).root α s) s := .root (.adm α) p
  have b : IsMonic Adm (.N τ) ((Width.N τ).root α ε) ε := .root (.adm α) q
  rw [𝒜.kernel_eq (.adm α) (by positivity)] at m h ⊢
  have y := 𝒜.quo_mem_polys a (v := v - s) (by linarith) (x := x) (by rw [sub_add_cancel]; exact m.1)
  obtain ⟨z, d, e⟩ := Lin.Map.mem_image.1 ((𝒜.multiples_eq (κ := Fin v) b (v := v - s) (by linarith) (by simpa)).le ⟨y, h.2⟩)
  have k := 𝒜.rem_add_quo a x
  rw [Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 m.2), zero_add, ← e, 𝒜.mul_mul a.poly b.poly] at k
  refine ⟨m.1, Lin.Map.mem_preimage.2 (Lin.Sub.mem_bot.2 ?_)⟩
  rw [← 𝒜.rem_pow (.adm α) (Width.ratio_add _ (Width.ratio_len _ p) (Width.ratio_len _ q)), ← k]
  simp only [pow_add]
  exact 𝒜.rem_mul_of_dvd (a.mul b) (a.mul b).poly (a.mul b).degLe (.of_forall fun _ => dvd_rfl) d (by linarith) (by simp)

theorem exists_near_of_leading (p : E.HasPackings) (k : ∀ w s : ℚ, E (𝒜.kernel (Fin v) w α s)) {X Γ : F.Sub (Fin v × ι)} (x : E X) (y : On 𝒜.sitesᶜ Y)
    {n : ℕ} (n0 : 0 < n) {ξ γ : ℝ} (h : ∀ s ≥ 0, s + (n : ℝ)⁻¹ ≤ v →
      exc (Γ ⊓ (𝒜.kernel (Fin v) v α s).left ι) (times (𝒜.kernel (Fin v) v α (s + (n : ℝ)⁻¹)) Y) ≤ ξ / n)
    (l : 2 * (exc X Γ + v * ξ) + v * rk Y - rk X < v * γ) : ∃ U, E U ∧ dist Y U < γ := by
  let V (i : ℕ) := 𝒜.kernel (Fin v) v α (i / n)
  have fit (i) (m : i ∈ range (v * n)) : ((i + 1 : ℕ) / n : ℝ) ≤ v := (div_le_iff₀ (by positivity)).2 (by exact_mod_cast mem_range.1 m)
  have a := sum_dist_graded_le (V := fun i => (V i).left ι) (n := v * n) (fun _ _ l => left_mono (kernel_anti (by gcongr)))
    (eq_of_le_of_rk_le le_top (by simp [V, 𝒜.rk_kernel, mul_comm])) (rk_eq_zero.1 (by simp [V, n0.ne', kernel_eq_bot, -rk_eq_zero, rk_bot])) X Γ (Y.right _)
  have b := sum_le_card_nsmul (range (v * n)) (fun i => exc (Γ ⊓ (V i).left ι) ((V (i + 1)).left ι ⊔ Y.right _)) (ξ / n) fun i m => by
    simpa [V, add_div, times] using h (i / n) (by positivity) (by simpa [add_div] using fit i m)
  have e (t : ℝ) : #(range (v * n)) • (t / n) = v * t := by simp; field_simp
  obtain ⟨i, m, d⟩ := exists_lt_of_sum_lt (g := fun _ => γ / n) (a.trans_lt (by rw [sum_const, rk_right, Nat.card_fin]; rw [e] at b ⊢; linarith))
  let Q := 𝒜.kernel (Fin v) ((i + 1 : ℕ) / n) α (i / n)
  have r : rk Q = (n : ℝ)⁻¹ := by rw [𝒜.rk_kernel (.adm α) (by positivity) (by gcongr; simp) (by simpa using fit i m)]; simp [add_div]
  have z : V (i + 1) ⊓ Q = ⊥ := by
    rw [← le_bot_iff, ← kernel_eq_bot (𝒜 := 𝒜) (α := α) (s := (i + 1 : ℕ) / n) (by positivity) (by simpa using fit i m)]; exact fun _ m => ⟨m.2.1, m.1.2⟩
  have mem (w s : ℕ) : E (𝒜.kernel (Fin v) (w / n) α (s / n)) := by simpa using k (w / n) (s / n)
  have mem' (s : ℕ) : E (V s) := by simpa using k v (s / n)
  refine exists_near_of_tens (V := Q) p (E.inf (E.sup (E.inf x (E.left (mem' i))) (E.left (mem' (i + 1)))) (E.left (mem (i + 1) i))) (On.indep_compl on_kernel y) ?_
  have : Q.tens Y = (Y.right _ ⊓ (V i).left ι ⊔ (V (i + 1)).left ι) ⊓ Q.left ι := by
    refine le_antisymm (le_inf (le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (left_mono ?_)))) inf_le_left) (le_inf inf_le_right ?_)
    · exact inf_le_inf_right _ (𝒜.polys_mono (fit i m))
    refine le_trans (inf_le_inf (sup_le (inf_le_of_left_le le_sup_right) le_sup_left) le_sup_left) ((times_inf (U := V (i + 1)) (V := Q) on_kernel on_kernel y).ge.trans ?_)
    simp [z, times]
  rw [this, r]; exact (dist_inf_inf ..).trans_lt (by rwa [dist_self, add_zero])

variable {𝔸 : Type} [Zero 𝔸] {Z : Cover 𝒜 𝔸} {a : 𝔸} {D : F.Map (Fin v) (Fin v)}

theorem excess_leading_le (h : Z.IsAt a α D) {d : ℕ} (d0 : 0 < d) (p : 0 ≤ s) (q : 0 ≤ ε) (l : s + ε ≤ v) {t : Finset 𝔸} (n : a ∉ t) {A : Adele → 𝔸 → F.Sub ι}
    (o : ∀ θ a, On 𝒜.sitesᶜ (A θ a)) (y : On 𝒜.sitesᶜ Y) {Γ} (e : Γ = t.inf fun a => Z.cond v a d ε (A · a)) :
    exc ((D.left ι).image Γ ⊓ (𝒜.kernel (Fin v) v α s).left ι) (times (𝒜.kernel (Fin v) v α (s + ε)) Y) ≤ exc Γ (Z.cond v a d ε fun _ => Y) := by
  let T := (D.inv h.bijective).comp (𝒜.quo (Fin v) ((Width.N τ).root α s))
  have oD := Class.HasMap.inv h.on_graph h.bijective
  have oT : (On 𝒜.sites).HasMap T := oD.comp (on_oper 𝒜 (IsMonic.root (.adm α) p).quo)
  refine le_trans (excess_mono₃ (le_inf ?_ inf_le_right) ?_) ((excess_inf_right_le _ _ ((𝒜.kernel (Fin v) v α s).left ι)).trans ((T.left ι).excess_preimage_le₄ ..))
  · rintro _ ⟨m', k⟩
    obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 m'
    simp only [e, Lin.Map.mem_preimage, Cover.glue, mem_finsetInf] at m ⊢
    intro b hb r hr
    have : (D.left ι) x ∈ times ((D.inv h.bijective).preimage (Z.arc v b d r ε) ⊓ 𝒜.kernel (Fin v) v α s) (A (Angle.node d r) b) := by
      rw [times_inf (oD.preimage (Z.on_arc ..)) on_kernel (o ..), times_preimage oD (Z.on_arc ..) (o ..)]
      exact Lin.Sub.mem_inf.2 ⟨Lin.Map.mem_preimage.2 (by simpa [times] using m b hb r hr), (show _ ≤ times _ _ from le_sup_left) k⟩
    refine Lin.Map.mem_preimage.1 ((times_preimage oT (Z.on_arc ..) (o ..)).le (times_mono (fun x m => ?_) this))
    exact Lin.Map.mem_preimage.2 (h.quo (ne_of_mem_of_not_mem hb n) (mem_range.1 hr) q p l (by simpa using m.2) (by simp [T]) (Lin.Map.mem_preimage.1 m.1))
  have oI (t : Finset ℕ) : On 𝒜.sites (t.inf (Z.arc v a d · ε)) := Class.finsetInf _ fun _ _ => Z.on_arc ..
  have : (Z.cond v a d ε fun _ => Y) = times ((range d).inf (Z.arc v a d · ε)) Y := by
    unfold Cover.cond Cover.glue
    induction range d using Finset.induction with
    | empty => simp [times]
    | insert r t _ ih => rw [inf_insert, inf_insert, ih, times_inf (Z.on_arc ..) (oI _) y]; rfl
  rw [this, ← times_preimage oT (oI _) y]
  refine le_trans (inf_le_inf_left _ le_sup_left) ((times_inf (oT.preimage (oI _)) on_kernel y).ge.trans (times_mono fun x m => mem_kernel_add p q l m.2 ?_))
  simpa [T] using h.inf_le d0 q (by linarith) fun r l => mem_finsetInf.1 (Lin.Map.mem_preimage.1 m.1) r (mem_range.2 l)

end RankTwoForms.Integers.Orbits.Galois
