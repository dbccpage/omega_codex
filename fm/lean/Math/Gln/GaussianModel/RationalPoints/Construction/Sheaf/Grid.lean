import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Translation
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Degree

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  {V : Vars c} {F G : Axis c} {x : Axis c → Z → ℝ} {B B' X Y N : L.Sub ι} {Q Q' : L.Sub Unit} {S : Set Site} {α φ ψ : Z → ℝ} {w η : ℝ} {g : Grid c} {s t : Finset ℕ}

namespace Grid

def net (Q : L.Sub Unit) (J : ℕ → L.Sub Unit) (B : ℕ → L.Sub ι) (s : Finset ℕ) : L.Sub ι := Q.pow ι ⊓ s.inf fun k => (J k).pow ι ⊔ B k

section
variable {J J' : ℕ → L.Sub Unit} {B B' : ℕ → L.Sub ι}

theorem net_eq (q : On S Q) (j : ∀ k, On S (J k)) (b : ∀ k, On Sᶜ (B k)) : net Q J B s = net Q (J · ⊓ Q) (B · ⊓ Q.pow ι) s := by
  ext x
  simp only [net, ← Vars.sup_inf_pow_eq (On.indep_compl (j _) (b _)).symm (On.indep_compl q (b _)).symm, mem_inf, mem_finsetInf]
  grind

theorem net_mem (P : Class L) (q : P Q) (j : ∀ k, P (J k)) (b : ∀ k, P (B k)) : P (net Q J B s) := by unfold net; in_class

theorem map_net {P : Class L} (φ : PHom P L) (q : P Q) (j : ∀ k, P (J k)) (b : ∀ k, P (B k)) : φ (net Q J B s) = net (φ Q) (φ <| J ·) (φ <| B ·) s := by
  rw [net, φ.map_inf (P.pow q) (by in_class), φ.map_pow q, φ.map_finsetInf (by intros; in_class)]
  simp only [net, φ.map_sup (P.pow (j _)) (b _), φ.map_pow (j _)]

theorem net_insert (k) : net Q J B (insert k s) = ((J k).pow ι ⊔ B k) ⊓ net Q J B s := by rw [net, Finset.inf_insert, inf_left_comm, net]

theorem matched_net {R} (q : Matched F G R w Q Q') (j : ∀ k, Matched F G R w (J k) (J' k)) (b : ∀ k, On F.sitesᶜ (B k)) (b' : ∀ k, On G.sitesᶜ (B k)) :
    Matched F G R w (net Q J (B · ⊓ Q.pow ι) s) (net Q' J' (B · ⊓ Q'.pow ι) s) := by
  have pow {Q Q' : L.Sub Unit} (q : Matched F G R w Q Q') : Matched F G R w (Q.pow ι) (Q'.pow ι) := by
    classical
    rw [← inf_eq_right.2 (pow_mono (κ := ι) (q.le.1.trans_eq (pow_unit _))), ← inf_eq_right.2 (pow_mono (κ := ι) (q.le.2.trans_eq (pow_unit _)))]
    refine (@Finset.univ ι (.ofFinite ι)).induction_on (motive := fun s => Matched F G R w
      ((F.K R ⊓ F.T (w + mass R)).pow ι ⊓ s.inf fun i => Q.comap (.pull fun _ => i))
      ((G.T w).pow ι ⊓ s.inf fun i => Q'.comap (.pull fun _ => i))) (by simpa using Matched.top) fun i s _ h => ?_
    simpa only [Finset.inf_insert, inf_assoc, inf_comm (s.inf _)] using h.inf_comap (.pull fun _ => i) q
  induction s using Finset.induction with
  | empty => simpa [net] using pow q
  | insert k s _ h => simpa only [net_insert, inf_comm (B k)] using ((pow (j k)).sup ((pow q).inf_off (b k) (b' k))).inf h

end

abbrev spot (α : Z → ℝ) (k : ℕ) : Z → ℝ := Z.shift (offset Z k) α

theorem add_spots (h : ∀ z, α z ≠ 0 → |Z.pos z| ≤ 1) (p : 0 ≤ α) (d : Disjoint s t) : ∑ k ∈ s, spot α k + ∑ k ∈ t, spot α k = (∑ k ∈ s, spot α k) ⊔ ∑ k ∈ t, spot α k := by
  ext z
  have pos (s : Finset ℕ) : 0 ≤ ∑ k ∈ s, spot α k z := Finset.sum_nonneg fun _ _ => p _
  simp only [Pi.add_apply, Pi.sup_apply, Finset.sum_apply]
  by_cases a : ∑ k ∈ s, spot α k z = 0; · simp only [a, zero_add, max_eq_right (pos t)]
  by_cases b : ∑ k ∈ t, spot α k z = 0; · simp only [b, add_zero, max_eq_left (pos s)]
  obtain ⟨i, m, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
  obtain ⟨j, n, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
  replace a := h _ a; replace b := h _ b
  simp [offset, abs_le] at a b
  have : (i : ℝ) < j + 1 ∧ (j : ℝ) < i + 1 := by constructor <;> linarith
  norm_cast at this
  exact (Finset.disjoint_left.1 d m ((show i = j by omega) ▸ n)).elim

theorem inf_spots {K : (Z → ℝ) → L.Sub Unit} (zero : K 0 = ⊤) (sup : ∀ {φ ψ}, Profile φ → Profile ψ → K (φ ⊔ ψ) = K φ ⊓ K ψ)
    (h : ∀ z, α z ≠ 0 → |Z.pos z| ≤ 1) (p : Profile α) (s : Finset ℕ) : s.inf (K <| spot α ·) = K (∑ k ∈ s, spot α k) := by
  induction s using Finset.induction with
  | empty => simp [zero]
  | insert k s n e =>
    have := add_spots h p.1 (Finset.disjoint_singleton_left.2 n)
    rw [Finset.sum_singleton] at this
    rw [Finset.inf_insert, Finset.sum_insert n, this, e, sup (p.shift _) (.sum fun _ _ => p.shift _)]

theorem mass_spots (p : Profile α) (s : Finset ℕ) : mass (∑ k ∈ s, spot α k) = s.card * mass α := by
  induction s using Finset.induction with
  | empty => simp
  | insert k s n e => rw [Finset.sum_insert n, (p.shift _).mass_add (.sum fun _ _ => p.shift _), e]; simp [n]; ring

theorem rk_Γ_le (o : F.Off X) : rk (F.Γ X) ≤ rk X := by simpa using F.rk_map_Γ_le o (1 : Mat ι ι)

theorem exists_third (n : S.Countable) (x : (c.Alg ⊓ Bdl) X) (y : (c.Alg ⊓ Bdl) Y) (z : c.C N) (p : 0 < η) :
    ∃ H : Axis c, Disjoint S H.sites ∧ rk (X ⊔ Y ⊔ N) ≤ rk (H.Γ X ⊔ H.Γ Y ⊔ N) + η := by
  have a : (c.Alg ⊓ Bdl) ((X.prod Y).prod N) := Class.prod _ (Class.prod _ x y) ⟨c.alg_of_const z, c.finiteHeight_of_const z⟩
  obtain ⟨T, t, l, o, o'⟩ := Site.exists_large ((Site.eventually_subset n).and <| (eventually_on ((X.prod Y).prod N)).and (eventually_on N))
  obtain ⟨H, w, d⟩ := Axis.exists_wide c t (ht ((X.prod Y).prod N) / η)
  have e (X Y N : L.Sub ι) : ((X.prod Y).prod N).map ((Mat.fst + .snd).comp .fst + .snd) = X ⊔ Y ⊔ N := by rw [Lin.Sub.map_fibre, ← Lin.Sub.sup_eq_map]
  have := H.le_rk_map_Γ ⟨a.1, On.compl o d.symm⟩ a.2 ((Mat.fst + .snd).comp .fst + .snd)
  rw [Lax.map_prod, Lax.map_prod, e, e, H.Γ_const z (On.compl o' d.symm)] at this
  exact ⟨H, d.mono_left l, this.trans (add_le_add le_rfl ((div_le_comm₀ p H.width_pos).1 w))⟩

theorem h0_product_le {P : L.Sub Unit} {a : ℝ} (q : IsSubbundlePair B B') (b : Bdl P) (i : Indep B P) (j : Indep B' P) (s : SlopesLe 0 ⊥ P (-a)) :
    h0 B (B ⊔ B' ⊓ P.pow ι) w ≤ h0 B B' (w - a) :=
  ((Axis.adds_sup_inf_pow q b i j).symm.h0_le s w).trans (by rw [neg_add_eq_sub]; exact mul_le_of_le_one_left (h0_nonneg q _) (by simpa using rk_le_one P))

variable [c.Spectral] [c.spectrum.Growth]

theorem rk_stairs (o : F.Off B) (o' : F.Off B') (q : IsSubbundlePair B B') (a : Smooth φ) (b : Smooth ψ) (le : φ ≤ ψ) (l : w ≤ F.width) :
    F.width * rk ((F.Γ B ⊓ (F.K φ).pow ι ⊔ F.Γ B' ⊓ (F.K ψ).pow ι) ⊓ (F.T w).pow ι) ≤ h0 ⊥ B (w - mass φ) + h0 B B' (w - mass ψ) := by
  refine le_of_forall_pos_le_add fun η p => ?_
  obtain ⟨S, n, f, u, u'⟩ := Site.exists_large ((Site.eventually_subset F.countable).and <| (eventually_on B).and (eventually_on B'))
  have _ := F.bundle_kernel a; have _ := F.bundle_kernel b; have pos := F.width_pos
  obtain ⟨H, d, h⟩ := exists_third (c := c) (X := F.Γ B ⊓ (F.K φ).pow ι) (Y := F.Γ B' ⊓ (F.K ψ).pow ι) n ⟨by in_class, by in_class⟩ ⟨by in_class, by in_class⟩
    (Class.bot _) (div_pos p pos)
  have d' := d.mono_left f; have _ := On.compl u d.symm; have _ := On.compl u' d.symm
  have Γ {X : L.Sub ι} {φ} (o : On H.sitesᶜ X) (s : Smooth φ) : H.Γ (F.Γ X ⊓ (F.K φ).pow ι) = F.Γ (X ⊓ (H.K (Z.adj φ)).pow ι) := by
    rw [H.Γ_inf, H.Γ_const (F.const_Γ X) (by in_class), Lax.map_pow, Axis.symm d' s.isOpen, F.Γ_inf, Lax.map_pow]
  have up := (rk_mono ((sup_le_sup_right (H.Γ.sup_le _ _) _).trans (H.Γ.sup_le _ _))).trans
    (rk_Γ_le (X := F.Γ B ⊓ (F.K φ).pow ι ⊔ F.Γ B' ⊓ (F.K ψ).pow ι ⊔ (F.T w).pow ι) (by in_class))
  rw [H.Γ_const (X := (F.T w).pow ι) (by in_class) (by in_class), eq_sub_of_add_eq (rk_sup_add_inf _ ((F.T w).pow ι)),
    eq_sub_of_add_eq (rk_sup_add_inf _ ((F.T w).pow ι))] at up
  rw [sup_bot_eq, sup_bot_eq] at h
  rw [Γ ‹_› a, Γ ‹_› b] at h up
  have r := rk_mono (inf_le_inf_right ((F.T w).pow ι) (F.Γ.sup_le (B ⊓ (H.K (Z.adj φ)).pow ι) (B' ⊓ (H.K (Z.adj ψ)).pow ι)))
  have e := F.rk_Γ_T (A := B ⊓ (H.K (Z.adj φ)).pow ι ⊔ B' ⊓ (H.K (Z.adj ψ)).pow ι) (by in_class) l
  have i {X : L.Sub ι} {φ} (o : On S X) : Indep X (H.K φ) := On.indep o (H.on_K subset_rfl) d
  have k {φ} (s : Smooth φ) : SlopesLe 0 ⊥ (H.K (Z.adj φ)) (-mass φ) := by simpa using Vars.slopesLe_K H s.adj
  have h₁ := h0_product_le (w := w) (isSubbundlePair_bot q.1) (H.bundle_kernel a.adj) .bot_left (i u) (k a)
  have h₂ := h0_product_le (w := w) q (H.bundle_kernel b.adj) (i u) (i u') (k b)
  have m := pow_mono (κ := ι) (H.K_anti a.adj.profile b.adj.profile fun z => mul_le_mul_of_nonneg_left (le _) (inv_pos.2 (Z.exp_pos z)).le)
  have h₃ := h0_subadd' (A := B ⊓ (H.K (Z.adj φ)).pow ι ⊔ B' ⊓ (H.K (Z.adj ψ)).pow ι) (isSubbundlePair_bot q.1) bot_le w
  grw [show (B ⊓ (H.K (Z.adj φ)).pow ι ⊔ B' ⊓ (H.K (Z.adj ψ)).pow ι) ⊓ B ≤ ⊥ ⊔ B ⊓ (H.K (Z.adj φ)).pow ι by order, h₁,
    sup_comm _ B, ← sup_assoc, sup_inf_self, h₂] at h₃
  nlinarith [mul_div_cancel₀ η pos.ne']

theorem rk_net_le (o : F.Off B) (o' : F.Off B') (q : IsSubbundlePair B B') (a : Smooth α) (small : ∀ z, α z ≠ 0 → |Z.pos z| ≤ 1) (d : Disjoint s t) (l : w ≤ F.width) :
    F.width * rk (F.Γ B' ⊓ (F.K (∑ k ∈ t, spot α k)).pow ι ⊓ net (F.T w) (F.K <| spot α ·) (fun k => c.tr (offset Z k) B) s) ≤
      h0 ⊥ B (w - t.card * mass α) + h0 B B' (w - t.card * mass α - s.card * mass α) + h1 ⊥ B (F.width - t.card * mass α - s.card * mass α) +
        F.width * exc (F.Γ B) (s.inf fun k => (F.K (spot α k)).pow ι ⊔ c.tr (offset Z k) B) := by
  have sm (s : Finset ℕ) : Smooth (∑ k ∈ s, spot α k) := .sum fun _ _ => a.shift _
  have pos := F.width_pos
  have main := rk_stairs o o' q (sm t) ((sm t).add (sm s)) (le_add_of_nonneg_right (sm s).2) l
  have r₁ := F.rk_Γ_K o (sm t).profile le_rfl
  have r₂ := F.rk_Γ_K o ((sm t).add (sm s)).profile le_rfl
  rw [(sm t).profile.mass_add (sm s).profile, add_spots small a.2 d.symm, F.K_sup (sm t).profile (sm s).profile] at main r₂
  simp only [mass_spots a.profile, F.T_width, inf_top_eq, ← sub_sub] at main r₁ r₂
  rw [pow_inf, ← inf_assoc] at main r₂
  have r₃ : F.width * exc (s.inf fun k => (F.K (spot α k)).pow ι ⊔ c.tr (offset Z k) B) ((F.K (∑ k ∈ s, spot α k)).pow ι) ≤ s.card * (mass α * rk B) := by
    grw [← inf_spots F.K_zero F.K_sup small a.profile, pow_finsetInf, exc_finsetInf_le_sum₂, Finset.mul_sum, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    grw [excess_sup_le₂, excess_self₃, zero_add, exc_pow_eq_rk_mul_one_sub (On.indep_compl (F.on_K subset_rfl) (c.on_tr _ o.2)).symm]
    have := (le_max_left ..).trans (F.rk_K (a.shift (offset Z k)).profile).ge
    rw [mass_shift] at this
    rw [c.rk_tr]; nlinarith [rk_nonneg B]
  have le : (F.K (∑ k ∈ s, spot α k)).pow ι ≤ s.inf fun k => (F.K (spot α k)).pow ι ⊔ c.tr (offset Z k) B := by
    rw [← inf_spots F.K_zero F.K_sup small a.profile, pow_finsetInf]; exact Finset.inf_mono_fun fun _ _ => le_sup_left
  rw [net]
  generalize (s.inf fun k => (F.K (spot α k)).pow ι ⊔ c.tr (offset Z k) B) = C, (F.K (∑ k ∈ s, spot α k)).pow ι = P, (F.K (∑ k ∈ t, spot α k)).pow ι = K at *
  have e₁ : exc (F.Γ B ⊓ K ⊔ P) C ≤ exc (F.Γ B) C := by grw [excess_sup_le₂, excess_eq_zero₂.2 le, add_zero, inf_le_left]
  have e₂ : rk (F.Γ B' ⊓ K ⊓ ((F.T w).pow ι ⊓ C)) ≤ rk ((F.Γ B ⊓ K ⊔ F.Γ B' ⊓ K ⊓ P) ⊓ (F.T w).pow ι) + exc C (F.Γ B ⊓ K ⊔ P) := by
    rw [inf_comm _ P, ← sup_inf_assoc_of_le _ (inf_le_inf_right K (F.Γ.mono q.3)), inf_assoc (_ ⊔ _), ← inf_assoc _ _ C, inf_comm _ C]
    exact (rk_le_rk_add_excess ..).trans (add_le_add le_rfl (excess_inf_right_le ..))
  rw [excess_of_ge₂ le] at r₃
  have a₁ := h0_sub_h1 ⊥ B (F.width - t.card * mass α)
  have a₂ := h0_sub_h1 ⊥ B (F.width - t.card * mass α - s.card * mass α)
  rw [rk_bot] at a₁ a₂
  linear_combination main + r₃ + F.width * (e₁ + e₂ + excess_swap₂ (F.Γ B ⊓ K ⊔ P) C - rk_sup_add_inf (F.Γ B ⊓ K) P) - r₁ + r₂ - a₁ + a₂ +
    h1_nonneg (isSubbundlePair_bot q.1) (F.width - t.card * mass α)

variable (c) in
theorem eventually_small : ∀ᶠ α in c.diagonals, Smooth α ∧ 0 < mass α ∧ ∀ z, α z ≠ 0 → |Z.pos z| ≤ 1 := by
  obtain ⟨δ, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (ContinuousAt.eventually_lt (f := fun z => |Z.pos z|) (g := fun _ => 1) (x₀ := 1) (by fun_prop) (by fun_prop) (by simp))
  filter_upwards [eventually_margin one_pos, diagonals_le (c.square.eventually_diagonal p)] with α s d
  exact ⟨s.1, d.mass_pos, fun z n => (h (d.1.3 n)).le⟩

theorem eventually_excess_gridPoint_le (o : F.Off B) (p : 0 < η) : ∀ᶠ α in c.diagonals, ∀ k, exc (F.Γ B) ((F.K (spot α k)).pow ι ⊔ c.tr (offset Z k) B) ≤ η * mass α := by
  obtain ⟨δ, p, h⟩ := Axis.values o p
  filter_upwards [diagonals_le (c.square.eventually_diagonal p)] with α d k
  have := h 1 α d.1
  rwa [c.tr_one, ← (c.tr (offset Z k)).exc_apply_apply (by in_class) (by in_class), c.tr_const (F.const_Γ B), PHom.map_sup _ (by in_class) o.1,
    PHom.map_pow _ (F.alg_K _), F.tr_K d.1.1.profile] at this

theorem eventually_excess_inf_gridPoints_le (o : F.Off B) (ℓ : ℝ) (p : 0 < η) :
    ∀ᶠ α in c.diagonals, ∀ s : Finset ℕ, s.card * mass α ≤ ℓ → exc (F.Γ B) (s.inf fun k => (F.K (spot α k)).pow ι ⊔ c.tr (offset Z k) B) ≤ η := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p ℓ
  filter_upwards [eventually_excess_gridPoint_le o p] with α h s k
  refine ((excess_mono₃ (Finset.le_inf (s := s) fun _ _ => le_refl (F.Γ B)) le_rfl).trans (exc_finsetInf_le_sum₂ ..)).trans ?_
  grw [Finset.sum_le_card_nsmul _ _ _ fun k _ => h k, nsmul_eq_mul]
  nlinarith

theorem rk_rat_le (o : F.Off B) (o' : F.Off B') (h : IsSubbundlePair B B') (ℓ : ℝ) (p : 0 < η) :
    ∀ᶠ α in c.diagonals, ∀ s t : Finset ℕ, Disjoint s t → s.card * mass α ≤ ℓ → ∀ w ≤ F.width,
      F.width * rk (F.Γ B' ⊓ (t.inf (fun k => F.K (Z.shift (offset Z k) α)) ⊓ F.T w).pow ι ⊓
        s.inf fun k => (F.K (Z.shift (offset Z k) α)).pow ι ⊔ c.tr (offset Z k) B) ≤
        h0 ⊥ B (w - t.card * mass α) + h0 B B' (w - t.card * mass α - s.card * mass α) + η := by
  obtain ⟨W, W0, small⟩ := ((eventually_ge_atTop (-ℓ)).and ((tendsto_h1 (isSubbundlePair_bot h.1)).eventually_lt_const (half_pos p))).exists
  obtain ⟨S, n, u, u'⟩ := Site.exists_large ((eventually_on B).and (eventually_on B'))
  obtain ⟨G, wide, d⟩ := Axis.exists_wide c n (F.width + ℓ + W)
  replace u : G.Off B := ⟨o.1, On.compl u d.symm⟩
  replace u' : G.Off B' := ⟨o'.1, On.compl u' d.symm⟩
  filter_upwards [eventually_small c, eventually_excess_inf_gridPoints_le u ℓ (div_pos (half_pos p) G.width_pos)] with α ⟨a, _, sm⟩ e s t d len w l
  have prof : Profile (∑ k ∈ t, spot α k) := .sum fun _ _ => a.profile.shift _
  have pos := F.width_pos
  rw [inf_spots F.K_zero F.K_sup sm a.profile]
  obtain big | room := le_total w (t.card * mass α)
  · grw [inf_le_left (b := s.inf _), F.rk_Γ_K o' prof l, mass_spots a.profile, h0_of_nonpos _ (sub_nonpos.2 big), ← h0_nonneg h, ← h0_bot_nonneg]
    simpa using p.le
  have l' : w ≤ G.width := by linarith
  have K {φ} (p : Profile φ) : Matched F G 0 w (F.K φ ⊓ F.T w) (G.K φ ⊓ G.T w) := by simpa using Matched.K (F := F) (G := G) (w := w) .zero p
  have T := K .zero
  simp only [Axis.K_zero, top_inf_eq] at T
  have m := matched_net (s := s) T (fun k => K (a.profile.shift (offset Z k))) (fun k => c.on_tr (offset Z k) o.2) fun k => c.on_tr _ u.2
  rw [← net_eq (F.on_T subset_rfl) (fun _ => F.on_K subset_rfl) fun k => c.on_tr _ o.2,
    ← net_eq (G.on_T subset_rfl) (fun _ => G.on_K subset_rfl) fun k => c.on_tr _ u.2] at m
  have r := (((Matched.Γ o' u').inf (matched_net (s := ∅) (K prof) (fun _ => T) (fun _ => o.2) fun _ => u.2)).inf m).rk_eq .zero (by simpa) l'
  have k := rk_net_le u u' h a sm d l'
  have e := (le_div_iff₀' G.width_pos).1 (e s len)
  have m := h1_anti (isSubbundlePair_bot h.1) (show W ≤ G.width - t.card * mass α - s.card * mass α by linarith)
  refine le_trans (le_of_eq_of_le ?_ k) (by linarith)
  convert r using 3 <;> simp only [net, pow_inf, Finset.inf_empty, Axis.K_zero, pow_top, mass_zero, add_zero, spot] <;> order

theorem tendsto_y : Tendsto Grid.y (thin c) c.generic := tendsto_comap.mono_left inf_le_left
theorem tendsto_α : Tendsto Grid.α (thin c) c.diagonals := tendsto_comap.mono_left inf_le_right

instance : (thin c).NeBot := Tendsto.neBot (x := c.generic ×ˢ c.diagonals) (f := fun p => ⟨p.1, p.2⟩)
  (tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_fst, tendsto_comap_iff.2 tendsto_snd⟩)

theorem eventually_good : ∀ᶠ g in thin c, g.Good :=
  ((tendsto_y.eventually Curve.general).and (tendsto_α.eventually (eventually_small c))).mono fun _ ⟨g, s, p, h⟩ => ⟨g, s, p, h _⟩

theorem tendsto_ε : Tendsto Grid.ε (thin c) (𝓝 0) := tendsto_order.2 ⟨fun _ l => eventually_good.mono fun _ h => l.trans h.pos,
  fun _ p => (tendsto_α.eventually (diagonals_le (c.square.eventually_mass_le (half_pos p)))).mono fun _ h => lt_of_le_of_lt h (half_lt_self p)⟩

theorem Good.smooth_point (h : g.Good) (k : ℕ) : Smooth (g.point k) := h.smooth.shift _
@[simp] theorem mass_point (g : Grid c) (k : ℕ) : mass (g.point k) = g.ε := by simp [point, ε]

theorem Good.inf_J (h : g.Good) (F : Axis c) (s : Finset ℕ) : s.inf (g.J · F) = F.value g.y (∑ k ∈ s, g.point k) :=
  inf_spots (F.value_zero h.1.1) (F.value_sup h.1.1) (fun _ => h.small) h.smooth.profile s

theorem Good.ideal (h : g.Good) (F : Axis c) (s : Finset ℕ) : F.Ideal (s.inf (g.J · F)) (s.card * g.ε) := by
  rw [h.inf_J, ε, ← mass_spots h.smooth.profile]; exact F.ideal_value h.1.1 (.sum fun k _ => (h.smooth_point k).profile)

theorem val_ev (f : V.Fits x) (h : V.SubsheafClass X) : ∀ᶠ g in thin c, ∀ k, g.val k (V.ev x X) = V.tr g.y (list k x) X :=
  (tendsto_y.eventually (f.val_ev h)).mono fun _ h _ => h.2 _

theorem eventually_J (F : Axis c) : ∀ᶠ g in thin c, (∀ k, g.y.Dom (F.K (spot g.α k))) ∧ ∀ k, g.y (F.K (spot g.α k)) = g.J k F :=
  ((tendsto_y.eventually F.eventually_value).and eventually_good).mono fun _ h => forall_and.1 fun k => h.1 _ (h.2.smooth_point k).profile

theorem exc_sections_grid_le (o : F.Off B) (p : 0 < η) : ∀ᶠ g in thin c, ∀ k, exc (F.Γ B) ((g.J k F).pow ι ⊔ g.val k B) ≤ η * g.ε := by
  filter_upwards [tendsto_α.eventually (eventually_excess_gridPoint_le o p), eventually_J F, tendsto_y.eventually ((c.eventually_dom o.1).and (Vars.val_const (F.const_Γ B)))]
    with g h ⟨j, e⟩ ⟨b, d, e'⟩ k
  have := h k
  rwa [← g.y.emb.exc_apply_apply d (Class.sup _ (Class.pow _ (j k)) (g.y.dom_tr _ b)), PHom.map_sup _ (Class.pow _ (j k)) (g.y.dom_tr _ b), PHom.map_pow _ (j k), e, e'] at this

theorem rk_le (o : F.Off B) (o' : F.Off B') (h : IsSubbundlePair B B') (ℓ : ℝ) (p : 0 < η) :
    ∀ᶠ g in thin c, ∀ s t : Finset ℕ, Disjoint s t → s.card * g.ε ≤ ℓ → ∀ w ≤ F.width,
      F.width * rk (F.Γ B' ⊓ (t.inf (g.J · F) ⊓ F.T w).pow ι ⊓ s.inf fun k => (g.J k F).pow ι ⊔ g.val k B) ≤
        h0 ⊥ B (w - t.card * g.ε) + h0 B B' (w - t.card * g.ε - s.card * g.ε) + η := by
  have T : Continuous F.T := by
    have s : IsScale fun t => F.T (F.width * t) := ⟨fun _ _ l => F.T_mono (mul_le_mul_of_nonneg_left l F.width_pos.le), fun a b => mul_left_cancel₀ F.width_pos.ne'
      ((F.rk_T (mul_le_of_le_one_right F.width_pos.le b)).trans (max_eq_left (mul_nonneg F.width_pos.le a)))⟩
    simpa only [Function.comp_def, mul_div_cancel₀ _ F.width_pos.ne', id] using s.continuous.comp (continuous_id.div_const F.width)
  filter_upwards [tendsto_α.eventually (rk_rat_le o o' h ℓ p), eventually_J F, tendsto_y.eventually ((c.eventually_dom o.1).and (Vars.val_const (F.const_Γ B'))),
    tendsto_y.eventually (c.eventually_dom_separable (TopologicalSpace.isSeparable_range T) (by simpa using fun w => c.alg_of_const (F.const_T w)))]
    with g h ⟨j, e⟩ ⟨b, d, e'⟩ T s t n len w l
  replace b (k) := g.y.dom_tr (offset Z k) b
  replace T := T _ ⟨w, rfl⟩
  have J := g.y.Dom.finsetInf (s := t) fun k _ => j k
  have N := net_mem (s := s) _ (g.y.Dom.inf J T) j b
  refine le_of_eq_of_le (congrArg _ ?_) (h s t n len w l)
  have := g.y.emb.rk_eq (g.y.Dom.inf d N)
  rw [PHom.map_inf _ d N, map_net _ (g.y.Dom.inf J T) j b, PHom.map_inf _ J T, PHom.map_finsetInf _ fun k _ => j k, g.y.map_const (F.const_T w), e'] at this
  simpa only [e, net, inf_assoc, val] using this

end Grid
end GaussianFoundations.Points.Construction
