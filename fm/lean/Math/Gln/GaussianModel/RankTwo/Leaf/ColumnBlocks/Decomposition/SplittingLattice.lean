import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Decomposition.NearlyIsotypicLattices
import Gln.GaussianModel.RankTwo.Points.Values.Basic

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {w : Weight Q.P} {X : Samp K Q.P} {q q' θ Θ ε : ℝ} {L M M' : K.Mod Unit} {N : K.Sub Unit} {B : Q.P → K.Sub Unit} {e e' : Q.P → ℝ} {V : (Fun K).Sub Unit}

theorem len_le_loss (l : L ≤ ball 0) (a : K.Sub Unit) (t : 0 < Θ) (u : Θ ≤ θ) :
    len (lat (a ⊔ span L)) (twist Θ (lat (a ⊔ span L) ⊔ twist (-θ) L) ⊔ sub a) ≤
      Θ * (exc (span L) a - excMod θ (span L) a + (rk (span L) - len L (ball θ) / θ)) := by
  have p := t.trans_le u
  have i := le_lat_span l
  have j : L ≤ lat (a ⊔ span L) := i.trans (lat_mono le_sup_right)
  have x : exc (span (lat (a ⊔ span L))) a = exc (span L) a := by simp [exc, sup_comm]
  have b := lat_le_ball (a ⊔ span L)
  generalize lat (a ⊔ span L) = Y at *
  have F (s) (p : 0 ≤ s) := (Tube.len_twist_values Y a p (by within)).symm.trans (len_eq_of_le_left j _ (by within))
  have d := len_eq_of_le_left (twist_le Y (sub_nonneg.2 u)) (L ⊔ (twist θ Y ⊔ sub a))
  rw [sup_left_comm _ L, ← sup_assoc (twist _ Y), sup_of_le_left (twist_le_twist (sub_le_self θ t.le) (le_refl Y)), len_twist_left _ Y _ (by within)] at d
  have c := Tube.len_values_le a j (sub_nonneg.2 u) (sub_le_self θ t.le) (by within)
  have g := len_mono_right L (show twist θ Y ⊔ sub a ≤ sub a ⊔ ball θ by grw [b]; simp)
  have g' := len_eq_of_le_left i (sub a ⊔ ball θ)
  have k := len_mono_right (lat (span L)) (show L ⊔ ball θ ≤ L ⊔ (sub a ⊔ ball θ) by order)
  have k' := (len_lat_ball _ p.le).symm.trans (len_eq_of_le_left i (ball θ))
  rw [show twist Θ (Y ⊔ twist (-θ) L) ⊔ sub a = twist (-(θ - Θ)) (L ⊔ (twist θ Y ⊔ sub a)) by simp [twist_twist, sub_eq_add_neg]; order]
  rw [x] at F
  refine le_of_mul_le_mul_left ?_ p
  rw [mul_left_comm, excMod, mul_add θ, mul_sub θ, mul_sub θ, mul_div_cancel₀ _ p.ne', mul_div_cancel₀ _ p.ne']
  linear_combination c - θ * (d + F θ p.le - F _ (sub_nonneg.2 u)) + Θ * (g + g' + k - k')

theorem exists_twist_fills (h : Q.IsGeneric w) (v : Q.Values w V fun z => N ⊓ B z) (c : core M = ⊥) (n : span M = N) (l : L ≤ M) (t : 0 < Θ) (p : 0 < ε) :
    ∃ k ≥ 0, ∃ e, Bdd e ∧ w e ≤ ε ∧ ∀ z, len (M ⊓ sub (B z ⊔ span L)) (twist Θ (M ⊔ twist (-k) L) ⊔ sub (B z)) ≤ Θ * e z := by
  obtain ⟨u, -, rfl⟩ := exists_act_lat (A := N) c (by rw [n])
  obtain ⟨L, i, rfl⟩ : ∃ L' ≤ lat N, u.act L' = L := ⟨lat N ⊓ u.submodulePreimage L, inf_le_left, by simpa [act_inf_preact]⟩
  let A z := N ⊓ u.preimage (N ⊓ B z)
  have a : Q.Values w _ A := (Q.values_const w N).inf (((Tracks.comap v .snd).inf (Q.values_const w u.graph)).map .fst)
  have := (h.tendsto_loss (Q.values_const w (span L)) a).add ((tendsto_len_div_atTop L).const_sub (rk (span L)))
  obtain ⟨k, s, r⟩ := ((eventually_ge_atTop Θ).and (this.eventually_le_const (by simpa))).exists
  refine ⟨k, t.le.trans s, fun z => exc (span L) (A z) - excMod k (span L) (A z) + (rk (span L) - len L (ball k) / k),
    .add (.sub (by fun_prop) (bdd_excMod _ _ _ (t.trans_le s))) (.const _), by have := h.isMean; simpa using r,
    fun z => le_trans ?_ (len_le_loss (i.trans (by simp)) (A z) t s)⟩
  have j : span L ≤ N := by simpa using span.mono i
  have e : u.act (lat N) ⊓ sub (B z ⊔ span (u.act L)) ≤ u.act (lat (A z ⊔ span L)) := by
    rw [← act_inf_preact, preact_sub, lat_inf_sub, span_act]; gcongr u.act (lat ?_)
    intro x m
    simp only [A, Lin.Sub.mem_inf, Lin.Sub.mem_sup, Lin.Map.mem_preimage, Lin.Map.mem_image] at m ⊢
    obtain ⟨m, b, hb, _, ⟨y, hy, rfl⟩, e⟩ := m
    have d := sub_mem m (j hy)
    refine ⟨x - y, ⟨d, ?_, by simpa [← e]⟩, y, hy, by simp⟩
    rw [← n, span_act, span_lat]; exact u.mem_image.2 ⟨_, d, rfl⟩
  have y : lat (A z ⊔ span L) ≤ lat N := lat_mono (sup_le inf_le_left j)
  refine (len_mono_left e _ (by within [act_mono u y])).trans (len_act_le_of u le_top ?_ (by within))
  simp only [top_inf_eq, act_sup, act_twist, act_sub]
  gcongr twist Θ (u.act ?_ ⊔ _) ⊔ sub ?_
  exact Lin.Map.image_le_iff.2 (inf_le_right.trans (u.preimage_mono inf_le_right))

theorem Covers.extend (a : Covers X Θ q M B e) (b : Covers X Θ q' M' (fun z => B z ⊔ span M) e') (h : Q.IsGeneric w) (v : Q.Values w V fun z => N ⊓ B z)
    (c : core (M ⊔ M') = ⊥) (n : span (M ⊔ M') = N) (t : 0 < Θ) (p : 0 < ε) :
    ∃ k d, Bdd d ∧ w d ≤ ε ∧ Covers X Θ (q + q') (twist k M ⊔ M') B fun z => e z + (e' z + d z) := by
  obtain ⟨k, s, d, x, y, r⟩ := exists_twist_fills h v c n le_sup_left t p
  have u := le_twist M (neg_nonpos.2 s)
  obtain ⟨⟨L, Γ, Z, i, m, l⟩, L', Γ', Z', i', m', l'⟩ := And.intro (a.act (A := B) (scalarMap (-k)) (by simp)) b
  rw [act_scalarMap] at m l
  refine ⟨-k, d, x, y, L ⊔ L', fun z => L ⊓ Γ z ⊔ L' ⊓ Γ' z, Z ⊔ Z', (i.mono fun _ => le_sup_left).sup (i'.mono fun _ => le_sup_right),
    by rw [sup_sup_sup_comm, m, m'], fun z => ?_⟩
  have g : Z ⊔ L ⊓ Γ z ≤ twist (-k) M := by order
  have g' : Z' ⊔ L' ⊓ Γ' z ≤ M' := by order
  specialize r z; specialize l z; specialize l' z
  rw [sup_right_comm M, sup_of_le_right u] at r
  rw [inf_of_le_right (sup_le_sup inf_le_left inf_le_left), sup_sup_sup_comm]
  generalize Z ⊔ L ⊓ Γ z = G, Z' ⊔ L' ⊓ Γ' z = G' at *
  clear m m' n c
  grw [mul_add, mul_add, ← r, ← l, ← l']
  refine (len_sup_le G G' _ (by within)).trans (add_le_add (by gcongr; simp) ?_)
  have := len_sup_le_add_kernel (Z := ⊥) (G := sub (B z ⊔ span M)) (D := twist Θ (twist (-k) M ⊔ M') ⊔ sub (B z)) g' (twist_le _ t.le)
    (le_sup_of_le_left (by simp)) (by within) (by simp)
  rw [sup_bot_eq, bot_sup_eq] at this
  exact this.trans (by gcongr; simp)

end RankTwoForms.Leaf.Near
