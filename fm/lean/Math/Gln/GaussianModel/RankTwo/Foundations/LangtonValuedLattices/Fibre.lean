import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser
import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {M J Y : K.Mod ι} {N X X' : K.Sub ι} {A A' : P → K.Sub ι} {c s t θ Λ : ℝ}

theorem ValuedField.bdd_excMod (θ : ℝ) (X Y : P → K.Sub ι) (p : 0 < θ := by positivity) : Bdd fun z => excMod θ (X z) (Y z) := by
  simp only [excMod_eq_excess _ _ p]; fun_prop

namespace Weight

variable (w : Weight P)

theorem mean_excMod (θ : ℝ) (A : P → K.Sub ι) (X) (p : 0 < θ := by positivity) :
    (w fun z => excMod θ X (A z)) = w.share (fun z => redMod θ (A z)) (redMod θ X) := w.congr fun _ => excMod_eq_excess _ _

theorem lenShare_eq_share (θ : ℝ) (i : Y ≤ ball 0) (A : P → K.Sub ι) (p : 0 < θ := by positivity) :
    w.lenShare (vanish (ball 0) A fun _ => θ) Y = θ * w.share (fun z => redMod θ (A z)) (fibMod θ Y) := by
  simp only [share, lenShare, ← fibMod_sub, excess_fibMod _ _ p, inf_of_le_left i, vanish_ball, div_const, sup_comm, mul_div_cancel₀ _ p.ne']

theorem lenHull_eq_hull (θ Λ : ℝ) (i : Y ≤ ball 0) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ Y (vanish (ball 0) A fun _ => θ) = θ * w.hull Λ (fibMod θ Y) fun z => redMod θ (A z) := by
  refine le_antisymm ((div_le_iff₀' p).1 <| w.le_hull fun V => (div_le_iff₀' p).2 ?_) (w.le_lenHull fun J j v => ?_)
  · have a := raiseMod_le_ball V; have b := ball_le_raiseMod V
    have e := excess_fibMod Y (raiseMod V) p
    rw [fibMod_raiseMod, inf_of_le_left i, sup_of_le_left b, eq_div_iff p.ne'] at e
    grw [w.lenHull_le_inf Λ Y _ (raiseMod V), w.lenShare_le_lenShare _ (inf_le_right (a := Y) (b := raiseMod V)), w.lenShare_eq_share θ a A, fibMod_raiseMod]
    linarith
  · grw [w.hull_le Λ _ _ (fibMod θ J), w.lenShare_eq_share θ (j.trans i) A, excess_fibMod Y J p, inf_of_le_left i, len_mono_right Y le_sup_left v]
    exact le_of_eq (by field_simp)

theorem hullAt_eq_hull (θ Λ : ℝ) (a : ∀ z, A z ≤ N) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.hullAt θ Λ (lat N) A = w.hull Λ (redMod θ N) fun z => redMod θ (A z) := by
  rw [w.hullAt_lat θ Λ a, w.lenHull_eq_hull θ Λ (lat_le_ball N) A, fibMod_lat, mul_div_cancel_left₀ _ p.ne']

theorem hull_redMod_le_hullAt (θ Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ (redMod θ N) (fun z => redMod θ (A z)) ≤ w.hullAt θ Λ (lat N) A :=
  le_of_mul_le_mul_left (by simpa only [w.lenHull_eq_hull θ Λ (lat_le_ball N) A, fibMod_lat] using w.lenHull_le_hullAt θ Λ (lat_le_ball N) A) p

def limShare (A : P → K.Sub ι) (X : K.Sub ι) : ℝ := sInf ((fun θ => w fun z => excMod θ X (A z)) '' Set.Ioi 0)

def Steady (A : P → K.Sub ι) : Prop := ∀ X, w.limShare A X ≤ w.share (fun z => red (A z)) (red X)

theorem share_red_le_excMod (θ : ℝ) (A : P → K.Sub ι) (X) (p : 0 < θ := by positivity) :
    w.share (fun z => red (A z)) (red X) ≤ w fun z => excMod θ X (A z) := w.mono (fun _ => red_le_excMod _ _) (by fun_prop) (bdd_excMod θ _ _)

theorem le_limShare (h : ∀ θ > 0, c ≤ w fun z => excMod θ X (A z)) : c ≤ w.limShare A X := le_csInf (by simp) (Set.forall_mem_image.2 h)

theorem limShare_le (θ : ℝ) (A : P → K.Sub ι) (X) (p : 0 < θ := by positivity) : w.limShare A X ≤ w fun z => excMod θ X (A z) :=
  csInf_le ⟨_, Set.forall_mem_image.2 fun θ p => w.share_red_le_excMod θ A X p⟩ ⟨θ, p, rfl⟩

theorem share_red_le_limShare (A : P → K.Sub ι) (X) : w.share (fun z => red (A z)) (red X) ≤ w.limShare A X :=
  w.le_limShare fun θ _ => w.share_red_le_excMod θ A X

theorem tendsto_limShare (A : P → K.Sub ι) (X) : Tendsto (fun θ => w fun z => excMod θ X (A z)) (𝓝[>] 0) (𝓝 (w.limShare A X)) :=
  MonotoneOn.tendsto_nhdsGT (fun s p t q h => w.mono (fun _ => excMod_mono _ _ h p) (bdd_excMod s _ _ p) (bdd_excMod t _ _ q))
    ⟨_, Set.forall_mem_image.2 fun θ p => w.share_red_le_excMod θ A X p⟩

theorem limShare_le_add (A : P → K.Sub ι) (X X') : w.limShare A X ≤ w.limShare A X' + w.mass * exc (red X) (red X') :=
  le_of_tendsto_of_tendsto (w.tendsto_limShare A X) ((w.tendsto_limShare A X').add ((tendsto_excMod_zero X X').const_mul _)) <|
    eventually_nhdsWithin_of_forall fun θ (p : 0 < θ) => by
      dsimp only; rw [w.mean_excMod θ A X, w.mean_excMod θ A X', excMod_eq_excess X X']; exact w.share_le_add_mass_mul_excess ..

theorem steady_iff : w.Steady A ↔ ∀ X, Tendsto (fun θ => w fun z => excMod θ X (A z)) (𝓝[>] 0) (𝓝 (w.share (fun z => red (A z)) (red X))) :=
  forall_congr' fun X => ⟨fun h => h.antisymm (w.share_red_le_limShare A X) ▸ w.tendsto_limShare A X,
    fun h => (tendsto_nhds_unique (w.tendsto_limShare A X) h).le⟩

theorem mul_le_lenHull (i : Y ≤ ball 0) (h : ∀ X ≤ span Y, c ≤ exc (fib Y) (red X) + Λ * w.limShare A X) (p : 0 ≤ θ := by positivity)
    (l : 0 ≤ Λ := by positivity) : θ * c ≤ w.lenHull Λ Y (vanish (ball 0) A fun _ => θ) := w.le_lenHull fun J j v => by
  have := GaussianFoundations.HarderNarasimhanLattice.le_of_increments (f := fun t => t * c - len Y (J ⊔ ball t) - Λ * w.lenShare (vanish (ball 0) A fun _ => t) J)
    (m := fun t => rk (lead t J)) p fun s t q o _ => by
      obtain rfl | o := o.eq_or_lt
      · simp
      have d := sub_pos.2 o
      obtain ⟨X, x, e⟩ := exists_lat_le (twist (-s) J)
      have a : len Y (J ⊔ ball s) + (t - s) * exc (fib Y) (lead t J) ≤ len Y (J ⊔ ball t) := by
        have I (s t) := (intervalIntegrable_rk_lead Y s t).sub (intervalIntegrable_rk_lead J s t)
        rw [len_sup_ball_eq_integral j i q, len_sup_ball_eq_integral j i (q.trans o.le), ← intervalIntegral.integral_add_adjacent_intervals (I 0 s) (I s t),
          ← smul_eq_mul, ← intervalIntegral.integral_const, add_le_add_iff_left]
        refine intervalIntegral.integral_mono_on o.le (by simp) (I s t) fun u k => ?_
        rw [← excess_of_ge₂ (lead_mono le_rfl j), ← lead_zero]; exact excess_mono₃ (lead_mono (q.trans k.1) le_rfl) (lead_mono k.2 le_rfl)
      have b : w.lenShare (vanish (ball 0) A fun _ => s) J + (t - s) * w.limShare A X ≤ w.lenShare (vanish (ball 0) A fun _ => t) J := by
        grw [w.limShare_le (t - s) A X, ← shareAt_ball, w.mul_shareAt _ _ _ d, lenShare, lenShare, ← map_add]
        refine w.mono (fun z => ?_) ((bdd_len _ (vanish _ A _)).add (bdd_len _ (vanish _ A _))) (bdd_len _ (vanish _ A _))
        have := (len_twist_add_slice J (ball 0 ⊔ sub (A z)) s d.le).ge
        grw [← len_mono_left (le_inf x (le_sup_of_le_left (b := sub (A z)) (lat_le_ball X))) (twist (t - s) (ball 0 ⊔ sub (A z)))] at this
        simpa [vanish] using this
      have k := (h X (by simpa using span.mono (x.trans ((twist _).mono j)))).trans (add_le_add_left (excess_triangle₄ _ (lead t J) _) _)
      rw [e, ← lead, excess_of_ge₂ (a := lead t J) (lead_mono o.le le_rfl)] at k
      linarith [mul_le_mul_of_nonneg_left b l, mul_le_mul_of_nonneg_left k d.le]
  linarith [len_nonneg Y (J ⊔ ball 0), len_mono_right Y (le_sup_left (b := ball θ)) v, mul_nonneg l (w.lenShare_nonneg (vanish (ball 0) A fun _ => 0) J)]

theorem hull_fib_le_lenHull (θ Λ : ℝ) (i : Y ≤ ball 0) (A : P → K.Sub ι) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    θ * w.hull Λ (fib Y) (fun z => red (A z)) ≤ w.lenHull Λ Y (vanish (ball 0) A fun _ => θ) :=
  w.mul_le_lenHull i fun X _ => by grw [← w.share_red_le_limShare, w.hull_le]

theorem hull_red_le_hullAt (θ Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ (red N) (fun z => red (A z)) ≤ w.hullAt θ Λ (lat N) A :=
  le_of_mul_le_mul_left (fib_lat N ▸ (w.hull_fib_le_lenHull θ Λ (lat_le_ball N) A).trans (w.lenHull_le_hullAt θ Λ (lat_le_ball N) A)) p

theorem forall_le_hullAt_iff (a : ∀ z, A z ≤ N) (l : 0 ≤ Λ := by positivity) :
    (∀ θ > 0, c ≤ w.hullAt θ Λ (lat N) A) ↔ ∀ X ≤ N, c ≤ exc N X + Λ * w.limShare A X := by
  refine ⟨fun h X i => ge_of_tendsto (((w.tendsto_limShare A X).const_mul Λ).const_add _) <| eventually_nhdsWithin_of_forall fun θ (p : 0 < θ) => ?_,
    fun h θ p => ?_⟩
  · grw [h θ p, w.hullAt_le θ Λ (lat N) A X, span_lat, lat_inf_sub, inf_of_le_right i, w.shareAt_lat θ i a]
  · rw [w.hullAt_lat θ Λ a, le_div_iff₀' p]
    exact w.mul_le_lenHull (lat_le_ball N) fun X i => by rw [span_lat] at i; simpa [excess_of_ge₂ i, excess_of_ge₂ (red.mono i)] using h X i

theorem tendsto_hullAt_of_minimiser (a : ∀ z, A z ≤ N) (i : X ≤ N) (m : w.IsMinimiser Λ (red N) (fun z => red (A z)) (red X))
    (h : w.limShare A X ≤ w.share (fun z => red (A z)) (red X)) (l : 0 ≤ Λ := by positivity) :
    Tendsto (w.hullAt · Λ (lat N) A) (𝓝[>] 0) (𝓝 (w.hull Λ (red N) fun z => red (A z))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun θ => exc N X + Λ * w fun z => excMod θ X (A z)) tendsto_const_nhds ?_
    (eventually_nhdsWithin_of_forall fun θ p => w.hull_red_le_hullAt θ Λ N A p) (eventually_nhdsWithin_of_forall fun θ (p : 0 < θ) => ?_)
  · simpa [← m.eq, h.antisymm (w.share_red_le_limShare A X), excess_of_ge₂ i, excess_of_ge₂ (red.mono i)] using
      ((w.tendsto_limShare A X).const_mul Λ).const_add (exc N X)
  · grw [w.hullAt_le θ Λ (lat N) A X, span_lat, lat_inf_sub, inf_of_le_right i, w.shareAt_lat θ i a]

variable {w}

theorem Steady.tendsto_hullAt (h : w.Steady A) (a : ∀ z, A z ≤ N) (l : 0 ≤ Λ := by positivity) :
    Tendsto (w.hullAt · Λ (lat N) A) (𝓝[>] 0) (𝓝 (w.hull Λ (red N) fun z => red (A z))) := by
  have m := w.isMinimiser Λ (red N) fun z => red (A z)
  obtain ⟨X, i, e⟩ := exists_red_le m.le
  exact w.tendsto_hullAt_of_minimiser a i (e ▸ m) (h X)

theorem Steady.le_hull_red (h : w.Steady A) (a : ∀ z, A z ≤ N) (k : ∀ θ > 0, c ≤ w.hullAt θ Λ (lat N) A) (l : 0 ≤ Λ := by positivity) :
    c ≤ w.hull Λ (red N) fun z => red (A z) := ge_of_tendsto (h.tendsto_hullAt a l) (eventually_nhdsWithin_of_forall k)

end Weight
end RankTwoForms
