import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] {ι : Type} [Finite ι] {T R : Set Site} {E U V W Y Z : L.Sub ι} {G : L.Sub Unit} {r x ε δ : ℝ}

def euler (x : ℝ) (U : L.Sub ι) : ℝ := x * rk U - ht U

structure Generated (T : Set Site) (x : ℝ) (U : L.Sub ι) : Prop where
  bdl : Bdl U
  off : On Tᶜ U
  slopes : SlopesGe 0 ⊥ U (-x)

theorem Generated.of_neutral (n : Neutral E) (o : On Tᶜ E) (p : 0 ≤ x) : Generated T x E :=
  ⟨n.1, o, slopesGe_zero.2 fun X b _ l => by nlinarith [n.2, ht_nonneg b, rk_mono l]⟩

theorem exists_generated (b : Bdl U) (o : On Tᶜ U) (x : ℝ) : ∃ V ≤ U, Generated T x V ∧ euler x U ≤ euler x V :=
  have s : IsSubbundlePair ⊥ U := ⟨Class.bot _, b, bot_le⟩
  ⟨_, step_le s _, ⟨bundle_step s _, on_step s (Class.bot _) o _, slopesGe_step s _⟩, by unfold euler; linarith [ht_step_le_right s (-x)]⟩

theorem Generated.euler_le (u : Generated T x U) (w : Bdl W) (g : Neutral G) (i : Indep U G) :
    rk G * euler (x + 1) U + euler (x + 1) W ≤ euler (x + 1) (U ⊔ W) + euler (x + 1) (U ⊓ G.pow ι ⊓ W) := by
  have v : Bdl (U ⊓ G.pow ι) := Class.inf _ u.bdl (Class.pow _ g.1)
  have a := ht_inf_pow u.bdl g.1 i
  have b := rk_inf_pow i
  have l : U ⊓ G.pow ι ≤ U := inf_le_left
  generalize U ⊓ G.pow ι = V at *
  have s : Bdl (V ⊔ W) := Class.sup _ v w
  have c := slopesGe_zero.1 u.slopes _ (Class.inf _ u.bdl s) bot_le inf_le_left
  have d := ht_sup_add_inf u.bdl s
  have e := rk_sup_add_inf U (V ⊔ W)
  rw [← sup_assoc, sup_of_le_left l] at d e
  rw [g.2] at a
  unfold euler
  linear_combination c + d + ht_sup_add_inf v w + a + rk_mono (inf_le_left : U ⊓ (V ⊔ W) ≤ U) - (x + 1) * (e + rk_sup_add_inf V W + b)

theorem hallRank_top : hallRank T ⊤ r U Z = r * (rk U - rk (hallSub T ⊤ r U Z)) + exc (hallSub T ⊤ r U Z) Z := by simp [hallRank]

theorem exists_copy {Q : Set Site} (cT : T.Countable) (cR : R.Countable) (g : On (T ∪ Q) G) (u : On Qᶜ U) :
    ∃ σ, perm σ U = U ∧ On (T ∪ Rᶜ) (perm σ G) := by
  obtain ⟨S, _, s, u⟩ := On.exists_countable u
  obtain ⟨σ, Q', f, -, _, _, o⟩ := exists_perm_fresh (cT.union s) cR G
  have : On (T ∪ Sᶜ) (perm σ G) := on_perm.2 (On.mono g fun a m => by have := f (σ a); have := σ.injective (a₁ := σ a) (a₂ := a); grind)
  refine ⟨σ, On.fixed (On.inr u) f, ?_⟩
  generalize perm σ G = G at *
  sites

variable [HasCopies L]

theorem exists_general (cT : T.Countable) (cR : R.Countable) (o : On Tᶜ U) (Z : L.Sub ι) (lo : 0 ≤ r) (hi : r ≤ 1) (e : 0 < ε) :
    ∃ (G : L.Sub Unit) (Q : Set Site), Q.Countable ∧ Disjoint R Q ∧ Neutral G ∧ rk G = r ∧ On (T ∪ Q) G ∧ On Qᶜ U ∧ On Qᶜ Z ∧
      hallRank T ⊤ r U Z ≤ exc (U ⊓ G.pow ι) Z + ε := by
  obtain ⟨η, p, s⟩ := exists_pos_mul_lt e (rk U + 1)
  obtain ⟨Q, G, P, g, rfl, d, h, j⟩ := exists_isHall (N := ⊤) (r := r) (J := ![U, Z]) (GaussianFoundations.Integers.rich (L := L) le_rfl) cT cR (Class.top _)
    (Class.top _) lo (by simpa) p fun _ => exchangeable_of_constants_le le_rfl _
  obtain ⟨z, J, m, n⟩ := j 1
  have u : On Qᶜ U := (j 0).1
  have n : dist Z J < η := n
  exact ⟨G, Q, h.countable, d, g, rfl, h.on_sites, u, z, by linarith [h.near (X := U) (by sites) m Z]⟩

theorem exists_down (cT : T.Countable) (cR : R.Countable) (g : Neutral G) (p : 0 < rk G) (o : On (T ∪ R) G) (u : On (T ∪ R)ᶜ U) (y : On (T ∪ R)ᶜ Y)
    (b : Bdl V) (l : V ≤ U ⊓ G.pow ι) (x : ℝ) : ∃ W ≤ U, Generated T x W ∧ rk G * exc W Y ≤ exc V Y ∧ euler x V ≤ rk G * euler x W := by
  obtain ⟨S, s, v, u', y'⟩ := Site.exists_large ((eventually_on V).and ((eventually_on U).and (eventually_on Y)))
  obtain ⟨c, n, d⟩ := (GaussianFoundations.Integers.rich (L := L) le_rfl).exists_cancel (E' := ⊥) (exchangeable_of_constants_le le_rfl _) g
    (bot_lt_iff_ne_bot.2 (by rintro rfl; simp at p)) (cT.union cR) (Class.bot _) o s
  have e {X : L.Sub ι} (h : On (T ∪ R)ᶜ X) (k : On S X) : exc (c.down V) X = exc V X / rk G := by
    rw [c.excess_down_left_eq_div (by sites) (by sites), inf_of_le_left (l.trans inf_le_right)]; simp
  have h := c.ht_down_le n (Class.bot _) b (by sites)
  have w := c.down_mem_class n (Class.bot _) b
  obtain ⟨σ, Q, f, -, -, _, off⟩ := exists_perm_fresh (S := S \ T) (s.mono fun _ h => h.1) cT (c.down V)
  have e {X : L.Sub ι} (h : On (T ∪ R)ᶜ X) (k : On S X) : exc (perm σ (c.down V)) X = exc V X / rk G := by
    rw [← e h k, ← (perm σ).excess_hom_eq (c.down V), On.fixed (X := X) (by sites) f]
  obtain ⟨W, i, a, k⟩ := exists_generated (T := T) ((subbundle_perm_iff σ).2 w) (by sites) x
  refine ⟨W, i.trans (excess_eq_zero₂.1 (by simp [e u u', l.trans inf_le_left])), a, ?_, le_trans ?_ (mul_le_mul_of_nonneg_left k p.le)⟩
  · rw [← le_div_iff₀' p, ← e y y']; gcongr
  · have r := e (Class.bot _) (Class.bot _)
    rw [excess_bot₂, excess_bot₂, eq_div_iff p.ne'] at r
    rw [rk_bot, sub_zero, le_div_iff₀ p] at h
    rw [euler, euler, ht_perm σ w]
    linear_combination h - x * r

theorem Generated.rk_le (u : Generated T x U) (cT : T.Countable) (z : Bdl Z) (p : 0 ≤ x) (lo : 0 < r) (hi : r ≤ 1)
    (best : ∀ W ≤ U, Generated T x W → r * euler x W - euler (x + 1) (W ⊔ Z) ≤ r * euler x U - euler (x + 1) (U ⊔ Z) + r * δ) :
    rk U ≤ rk (hallSub T ⊤ r U Z) + δ := by
  have y {Q} (a : On Qᶜ U) (b : On Qᶜ Z) : On (T ∪ Q)ᶜ (hallSub T ⊤ r U Z) := hallSub_on (Class.top _) (by sites [u.off]) (by sites)
  have l : hallSub T ⊤ r U Z ≤ U := hallSub_le
  have hall {ε} := exists_general (ε := ε) cT cT u.off Z lo.le hi
  simp only [hallRank_top] at hall
  generalize hallSub T ⊤ r U Z = Y at *
  by_contra! gap
  obtain ⟨c, c0, gap⟩ : ∃ c > 0, rk U = rk Y + δ + 2 * c := ⟨(rk U - (rk Y + δ)) / 2, by linarith, by ring⟩
  have wong (n : ℕ) : ∀ η > 0, η ≤ c → ∃ W ≤ U, Generated T x W ∧ exc W Y ≤ η ∧ n * c ≤ euler x W := by
    induction n with
    | zero => exact fun η e _ => ⟨⊥, bot_le, .of_neutral (Class.bot _) (Class.bot _) p, (excess_eq_zero₂.2 bot_le).trans_le e.le, by simp [euler]⟩
    | succ n ih =>
      intro η e small
      obtain ⟨W, i, w, near, big⟩ := ih (r * η / 2) (by positivity) (by nlinarith)
      obtain ⟨G, Q, q, -, g, rfl, o, a, b, h⟩ := hall (ε := r * η / 2) (by positivity)
      have y := y a b
      have a : On (T ∪ Q)ᶜ U := by sites [u.off]
      have s : Bdl (W ⊔ Z) := Class.sup _ w.bdl z
      have main := u.euler_le s g (by sites)
      rw [← sup_assoc, sup_of_le_left i] at main
      have ry := rk_inf_pow (X := Y) (Q := G) (by sites)
      have k : exc (U ⊓ G.pow ι ⊓ (W ⊔ Z)) (Y ⊓ G.pow ι) ≤ rk G * η := by
        have t := excess_triangle₄ (U ⊓ G.pow ι ⊓ (W ⊔ Z)) (U ⊓ G.pow ι ⊓ (Y ⊔ Z)) (Y ⊓ G.pow ι)
        have m := (excess_inf_inf (U ⊓ G.pow ι) (W ⊔ Z) (U ⊓ G.pow ι) (Y ⊔ Z))
        have t' := (excess_triangle₄ (U ⊓ G.pow ι) (Y ⊔ Z) Z)
        rw [excess_of_ge₂ (le_inf (inf_le_inf_right _ l) (inf_le_left.trans le_sup_left))] at t
        linarith [excess_self₃ (U ⊓ G.pow ι), excess_sup_right_le W Y Z, excess_sup_le₂ Y Z Z, excess_self₃ Z, excess_eq_rank_sub_rank_inf₂ (U ⊓ G.pow ι) (Y ⊔ Z),
          rk_inf_pow (X := U) (Q := G) (by sites)]
      obtain ⟨V, j, v, near, grow⟩ := exists_down cT q g lo o a y (Class.inf _ (Class.inf _ u.bdl (Class.pow _ g.1)) s) inf_le_left x
      refine ⟨V, j, v, le_of_mul_le_mul_left (near.trans ((excess_mono₃ le_rfl inf_le_left).trans k)) lo, le_of_mul_le_mul_left ?_ lo⟩
      have best := best W i w
      have t := rk_le_rk_add_excess (U ⊓ G.pow ι ⊓ (W ⊔ Z)) (Y ⊓ G.pow ι)
      unfold euler at *
      push_cast
      linear_combination grow + main + best + t + k + ry + rk G * (big + small - gap)
  obtain ⟨n, h⟩ := exists_nat_gt (x * rk U / c)
  obtain ⟨W, i, w, -, big⟩ := wong n c c0 le_rfl
  rw [div_lt_iff₀ c0] at h
  unfold euler at big
  nlinarith [rk_mono i, ht_nonneg w.bdl]

theorem exists_semistable {H : L.Sub Unit} {S Q : Set Site} (cS : S.Countable) (cQ : Q.Countable) (n : Neutral E) (o : On (S ∪ Q)ᶜ E) (z : Bdl Z)
    (oZ : On Qᶜ Z) (l : Z ≤ E) (h : Neutral H) (o' : On (S ∪ Q) H)
    (lo : rk H < r) (hi : r ≤ 1) (p : 0 < x) (e : 0 < ε) :
    ∃ U ≤ E, Generated S x U ∧ (r - rk H) * exc E (U ⊔ Z) ≤ r * (exc E (E ⊓ H.pow ι ⊔ Z) + (rk E + ht Z) / x) ∧
      ∀ R : Set Site, R.Countable → ∃ G : L.Sub Unit, Neutral G ∧ rk G = r ∧ On (S ∪ Rᶜ) G ∧ exc U (U ⊓ G.pow ι ⊔ Z) ≤ ε := by
  have cT := cS.union cQ
  generalize eT : S ∪ Q = T at *
  have r0 := (rk_nonneg H).trans_lt lo
  let Ψ (U : {U // U ≤ E ∧ Generated T x U}) := r * euler x U.1 - euler (x + 1) (U.1 ⊔ Z)
  let top : {U // U ≤ E ∧ Generated T x U} := ⟨E, le_rfl, .of_neutral n o p.le⟩
  have bdd : BddAbove (Set.range Ψ) := ⟨x * rk E + ht Z, Set.forall_mem_range.2 fun ⟨U, i, u⟩ => by
    have := slopesGe_zero.1 u.slopes ⊥ (Class.bot _) le_rfl bot_le
    simp only [Ψ, euler, rk_bot, ht_bot] at *
    nlinarith [ht_sup_le u.bdl z, rk_mono i, rk_nonneg (U ⊔ Z)]⟩
  obtain ⟨⟨U, i, u⟩, good, best⟩ : ∃ U, Ψ top ≤ Ψ U ∧ ∀ W, Ψ W ≤ Ψ U + r * (ε / 2) := by
    have := Nonempty.intro top
    obtain ⟨U, h⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ U, Ψ U) (b := r * (ε / 2)) (by positivity))
    rcases le_total (Ψ top) (Ψ U) with k | k
    exacts [⟨U, k, fun W => by linarith [le_ciSup bdd W]⟩, ⟨top, le_rfl, fun W => by linarith [le_ciSup bdd W]⟩]
  subst eT
  refine ⟨U, i, ⟨u.bdl, by sites [u.off], u.slopes⟩, ?_, fun R c => ?_⟩
  · have main := u.euler_le z h (by sites [u.off])
    have a : rk (U ⊓ H.pow ι ⊓ Z) ≤ rk (E ⊓ H.pow ι ⊓ Z) := by gcongr
    have b := ht_nonneg (Class.inf _ (Class.inf _ u.bdl (Class.pow (κ := ι) _ h.1)) z)
    have c := ht_nonneg (Class.sup _ u.bdl z)
    have d := rk_sup_add_inf (E ⊓ H.pow ι) Z
    rw [rk_inf_pow (X := E) (Q := H) (by sites)] at d
    rw [excess_of_ge₂ (sup_le i l), excess_of_ge₂ (sup_le inf_le_left l)]
    have x1 : 0 < x + 1 := by linarith
    have k : rk E * rk H + ht Z ≤ (x + 1) * ((rk E + ht Z) / x) := by
      rw [mul_div_assoc', le_div_iff₀ p]; nlinarith [ht_nonneg z, rk_nonneg E, mul_nonneg p.le (rk_nonneg E)]
    simp only [Ψ, top, euler, sup_of_le_left l, n.2] at good main
    have s := sub_pos.2 lo
    have := rk_nonneg H
    refine le_of_mul_le_mul_left ?_ x1
    linear_combination rk H * good + r * (main + b + k + (x + 1) * (a + d) + rk H * rk_nonneg U) + mul_nonneg s.le c
  · have h := u.rk_le cT z p.le r0 hi fun W j w => best ⟨W, j.trans i, w⟩
    obtain ⟨G, Q', -, -, g, k, o, _, _, hall⟩ := exists_general cT c u.off Z r0.le hi (half_pos e)
    obtain ⟨σ, f, s⟩ := exists_copy (Q := Q ∪ Q') (U := U.prod Z) (G := G) cS c (by sites) (by sites [u.off])
    rw [Lax.map_prod, prod_inj] at f
    refine ⟨perm σ G, by simpa, by simpa, s, ?_⟩
    rw [← f.1, ← f.2, ← Lax.map_pow, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq]
    have y : hallSub (S ∪ Q) ⊤ r U Z ≤ U := hallSub_le
    rw [hallRank_top] at hall
    have : exc U (U ⊓ G.pow ι ⊔ Z) = exc U Z - exc (U ⊓ G.pow ι) Z := by simp [exc, ← sup_assoc]
    nlinarith [excess_triangle₄ U (hallSub (S ∪ Q) ⊤ r U Z) Z, excess_of_ge₂ y, rk_mono y]

end RankTwoForms.Integers.Frames
