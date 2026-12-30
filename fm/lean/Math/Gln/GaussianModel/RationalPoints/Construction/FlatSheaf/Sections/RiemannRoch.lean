import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Variance
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.SectionsAndValues
import Gln.GaussianModel.RationalPoints.Construction.Peeling.QuotientSections
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Twists
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Quadratic

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Finset
open scoped RealInnerProductSpace
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] {a δ μ B : ℝ}

def chi (V : Vars c) (x v : Axis c → c.spectrum.N) (Y : L.Sub ι) : ℝ := limUnder atTop fun a => (V.lifts x).fits.q Y a v 0 - a * V.deg v Y

abbrev alone (v : Axis c → c.spectrum.N) : Peel.Mixture c Unit := ⟨fun _ => 1, fun _ => v, fun _ => one_pos⟩

theorem chi_eq (V : Vars c) (x v) (Y : L.Sub ι) : (V.lifts x).fits.chi (alone v) Y = chi V x v Y := by simp [Vars.Fits.chi, chi, Vars.mix_d]

theorem le_chi {V : Vars c} {Y Y' : L.Sub ι} {χ} (r : V.Roch Y Y' χ) (x v) : χ x v ≤ chi V x v Y' - chi V x v Y := by
  simpa [chi_eq] using r.le_chi (V.lifts x) (alone v)

theorem h0_pow {V : Vars c} {v} {Y Y' : L.Sub Unit} (h : V.IsFiniteDegreeSubquotient v Y Y') (a) : V.h0 v (Y.pow ι) (Y'.pow ι) a = Nat.card ι * V.h0 v Y Y' a ∧
    V.h1 v (Y.pow ι) (Y'.pow ι) a = Nat.card ι * V.h1 v Y Y' a := by
  have q := evaluated h
  have e (Q : L.Sub Unit) : Q.pow ι = (pi fun _ : ι => Q).reindex (.prodPUnit ι) := by ext; simp
  have k (a) : h0 ((V.ev (V.lift v) Y).pow ι) ((V.ev (V.lift v) Y').pow ι) a = Nat.card ι * h0 (V.ev (V.lift v) Y) (V.ev (V.lift v) Y') a := by
    have := Fintype.ofFinite ι
    rw [e, e, (alike_reindex _ (.pi fun _ => q)).h0_eq, h0_pi fun _ => q]; simp
  simp only [Vars.h0, Vars.h1, PHom.map_pow _ h.left.2.1, PHom.map_pow _ h.right.2.1, k, true_and]
  have d := h0_sub_h1 ((V.ev (V.lift v) Y).pow ι) ((V.ev (V.lift v) Y').pow ι) (a + V.ν (V.lift v))
  rw [k, ht_pow q.1, ht_pow q.2, rk_pow, rk_pow] at d
  linear_combination Nat.card ι * h0_sub_h1 (V.ev (V.lift v) Y) (V.ev (V.lift v) Y') (a + V.ν (V.lift v)) - d

namespace Piece
variable (P : Piece c U) (ι) (x v : U) (t : c.spectrum.N)

def IsChern (g : Form U) : Prop := ∀ u, P.vars.deg (P.probe u) P.hi - P.vars.deg (P.probe u) P.lo = P.size * g u

def poles : Filter (Pole c) := comap Pole.order atTop ⊓ 𝓟 {b | b.Off P.vars P.lo P.hi}

def quot (b : Pole c) (a : ℝ) : ℝ :=
  (P.vars.lifts (P.probe x)).fits.quot b (P.bot : L.Sub ι) P.top (a - P.form x) (P.probe v) t - P.form v * P.h0 x (P.bot : L.Sub ι) P.top a

variable [FiniteDimensional ℝ U]

def disc (g : Form U) : ℝ :=
  Nat.card ι * (P.size * g.ch x v) - (chi P.vars (P.probe x) (P.probe v) (P.top : L.Sub ι) - chi P.vars (P.probe x) (P.probe v) (P.bot : L.Sub ι))

def euler (g : Form U) : ℝ := Nat.card ι * (P.size * ((g x - P.form x) * (g v - P.form v) - ‖t + g.kappa x v‖ ^ 2)) - P.disc ι x v g

instance : P.poles.NeBot := neBot_of_le (f := Pole.large c) (le_inf inf_le_left (le_principal_iff.2 (Pole.eventually_off ..)))

omit [FiniteDimensional ℝ U] in
theorem isSubbundlePair_bot_top : P.vars.IsFiniteDegreeSubquotient (P.probe x) (P.bot : L.Sub ι) P.top := P.fin_bot.isSubbundlePair_of_fin P.fin_top P.bot_le_top x

variable {P} in
omit [FiniteDimensional ℝ U] [c.spectrum.Growth] in
theorem off_pow {b : Pole c} (o : b.Off P.vars P.lo P.hi) : b.Off P.vars (P.bot : L.Sub ι) P.top :=
  o.imp fun _ h => ⟨h.1, Class.pow _ h.2.1, Class.pow _ h.2.2.1, h.2.2.2⟩

variable {P ι} in
omit [FiniteDimensional ℝ U] [c.spectrum.Growth] in
theorem eventually_poles {p : Pole c → Prop} (h : ∀ᶠ b : Pole c in comap Pole.order atTop, b.Off P.vars (P.bot : L.Sub ι) P.top → p b) : ∀ᶠ b in P.poles, p b :=
  eventually_inf_principal.2 (h.mono fun _ h o => h (off_pow ι o))

omit [FiniteDimensional ℝ U] in
theorem tendsto_h0 (a) : let D := P.vars.lift (P.probe x)
    Tendsto (fun b : Pole c => 2 * (h0 ⊥ (b.sheaf (P.vars.ev D (P.bot : L.Sub ι)) (P.vars.ev D P.top)) (a - P.form x + b.order + P.vars.ν D) -
      P.vars.h0 (P.probe x) ⊥ (P.bot : L.Sub ι) (a - P.form x + b.order))) P.poles (𝓝 (P.h0 x (P.bot : L.Sub ι) P.top a)) := by
  have k := eventually_poles (.of_forall fun b o => (P.vars.lifts (P.probe x)).h0_pole_mem (P.isSubbundlePair_bot_top ι x) (b := b) o (a - P.form x))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds (k.mono fun _ h => h.1) (k.mono fun _ h => h.2)
  have t : Tendsto (fun b : Pole c => P.vars.h1 (P.probe x) ⊥ (P.bot : L.Sub ι) (a - P.form x + b.order)) P.poles (𝓝 0) :=
    (tendsto_h1 (evaluated ⟨Class.bot _, (P.fin_bot (ι := ι)).fin x, bot_le, P.has_bot.le_ambient_pow⟩)).comp
      (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ (tendsto_comap.mono_left inf_le_left)))
  simpa [Piece.h0] using (t.const_mul 2).const_sub (P.vars.h0 (P.probe x) (P.bot : L.Sub ι) P.top (a - P.form x))

namespace Moderate
variable {P} (m : P.Moderate) {g : Form U}
include m

omit [FiniteDimensional ℝ U] in
theorem steps {Y} (y : Y = P.lo ∨ Y = P.hi) : P.vars.Moderate (P.probe x) (alone (P.probe v)) (Y.pow ι) fun i => i := by
  have s (u) : Square P.vars (P.probe u) ⊥ Y ∧ Square P.vars (P.probe u) Y P.vars.amb := by
    rcases y with rfl | rfl
    exacts [⟨m.below u, (m.square u).trans (m.above u)⟩, ⟨(m.below u).trans (m.square u), m.above u⟩]
  have b : (⊥ : L.Sub Unit).pow ι = ⊥ := by ext; simp [funext_iff]
  suffices h : _ by simpa using Vars.Moderate.of_summable (x := P.probe x) (P := alone (P.probe v)) (Y := Y.pow ι) (V := P.vars)
                        (fun _ h => Lin.Sub.mem_pow.2 fun i => (s x).2.subq.le (Lin.Sub.mem_pow.1 h i)) h
  intro u n
  obtain ⟨u, rfl⟩ : ∃ y, u = P.probe y := n.elim (⟨x, ·⟩) fun ⟨_, e⟩ => ⟨v, e.symm⟩
  refine ⟨Class.pow _ (s u).1.subq.right, ?_⟩
  simp only [← b, (h0_pow (s u).1.subq _).2, (h0_pow (s u).2.subq _).1]
  exact ((s u).1.summable_h1.mul_left _).add ((s u).2.summable_h0.mul_left _)

theorem tendsto_q {Y} (y : Y = P.lo ∨ Y = P.hi) (e : ∀ u, P.vars.deg (P.probe u) (Y.pow ι) = g u) :
    Tendsto (fun a => (P.vars.lifts (P.probe x)).fits.q (Y.pow ι) a (P.probe v) t - a * g v) atTop
      (𝓝 (chi P.vars (P.probe x) (P.probe v) (Y.pow ι) - 2 * ⟪g.kappa x v, t⟫ - rk (Y.pow ι) * ‖t‖ ^ 2)) := by
  have f (u) : P.vars.Fin (P.probe u) (Y.pow ι) := Class.pow _ (y.elim (· ▸ (P.subq u).left) (· ▸ (P.subq u).right))
  have k := (m.steps ι x v y).tendsto_twist (P.vars.lifts _) (fun u => ⟨f u, e u⟩) (j := ()) rfl rfl t
  convert ((m.steps ι x v y).tendsto_chi (P.vars.lifts _)).add k using 2
  · simp [Vars.mix_d, e]
  · rw [chi_eq]; ring

theorem tendsto_bot (e : ∀ u, P.vars.deg (P.probe u) (P.bot : L.Sub ι) = g u) :
    Tendsto (fun a => (P.vars.lifts (P.probe x)).fits.q (P.bot : L.Sub ι) a (P.probe v) t - a * g v) atTop
      (𝓝 (chi P.vars (P.probe x) (P.probe v) (P.bot : L.Sub ι) - 2 * ⟪g.kappa x v, t⟫ - rk (P.bot : L.Sub ι) * ‖t‖ ^ 2)) := m.tendsto_q ι x v t (.inl rfl) e

omit [FiniteDimensional ℝ U] in
theorem on_axis {b : Pole c} {F w} (o : b.Off P.vars P.lo P.hi) (n : (P.vars.lifts (P.probe x)).fits.wide.New F w) (o₁ : On F.sitesᶜ P.lo) (o₂ : On F.sitesᶜ P.hi)
    (o₃ : On F.sitesᶜ b.B) :
    let D := P.vars.lift (P.probe x)
    let A := b.sheaf (P.vars.ev D (P.bot : L.Sub ι)) (P.vars.ev D P.top)
    let X := F.Γ (P.vars.ev D (P.bot : L.Sub ι)) ⊓ (F.T w).pow ι
    let Y := F.Γ A ⊓ (F.T w).pow ι
    let u := Function.update (P.probe v) F t
    n.vars.IsFiniteDegreeSubquotient u X Y ∧ ∀ a, w = a - P.form x + b.order + P.vars.ν D → ∀ s, 2 * F.width * (n.vars.h0 u X Y (s - P.form v) - n.vars.h1 u X Y (s - P.form v)) =
      P.quot ι x v t b a + P.form v * P.h0 x (P.bot : L.Sub ι) P.top a +
        (s - P.form v) * (2 * (h0 ⊥ A (a - P.form x + b.order + P.vars.ν D) - P.vars.h0 (P.probe x) ⊥ (P.bot : L.Sub ι) (a - P.form x + b.order))) := by
  intro D A X Y u
  have d := P.vars.lifts (P.probe x)
  have h := P.isSubbundlePair_bot_top ι x
  obtain ⟨mov, q⟩ := d.moving_and_subquotient_poleSheaf h (off_pow ι o)
  have on {Y} (h : P.vars.SubsheafClass Y) (o : On F.sitesᶜ Y) : On F.sitesᶜ (P.vars.ev D (Y.pow ι)) :=
    d.fits.on_ev (Vars.moving_of_subsheaf (Class.pow _ h)) n.disjoint.subset_compl_right (Class.pow _ o)
  have oX := on P.sh_lo o₁
  have oY : On F.sitesᶜ A := Class.sup _ oX (Class.inf _ (on P.sh_hi o₂) (Class.pow _ o₃))
  have mX := d.fits.moving_eval h.left.2.1
  have lX := d.ev_le_wide h.left.1 (h.le.trans h.le_ambient_pow)
  have lY : A ≤ _ := sup_le lX (inf_le_left.trans (d.ev_le_wide h.right.1 h.le_ambient_pow))
  have k : n.vars.IsFiniteDegreeSubquotient u X Y := ⟨(m.steps ι x v (.inl rfl)).fin_sections d n (Class.pow _ o₁) () t,
    d.fin_pole h (m.steps ι x v (.inl rfl)) (m.steps ι x v (.inr rfl)) (by simpa [Rules.h0_of_nonpos] using b.h0_eq 0) (off_pow ι o) n
      (Class.pow _ o₁) (Class.pow _ o₂) o₃ () t, inf_le_inf_right _ (F.Γ.mono q.le),
    fun _ h => n.newVars_ambient ▸ mem_pow.2 fun i => ⟨mem_pow.1 h.2 i, mem_pow.1 (((F.Γ.mono lY).trans
      (F.Γ_const (Class.pow _ (Vars.const_of_sh (Vars.subsheaf_ambient _))) (Class.pow _ (Class.finsetInf _ fun G g =>
        G.on_T ((Vars.sites_subset _ g).trans n.disjoint.subset_compl_right)))).le) h.1) i⟩⟩
  refine ⟨k, fun a e s => ?_⟩
  rw [Vars.h0_sub_h1 k.left.1 k.right.1, quot, Vars.Fits.quot, Vars.Fits.q, Vars.h0, PHom.map_bot, ← e, ← n.q_eq mov oY q.2 lY k.right, ← n.q_eq mX oX q.1 lX k.left,
    ← F.rk_Γ_T ⟨Vars.alg_of_moving mov, oY⟩ n.lt.le, ← F.rk_Γ_T ⟨Vars.alg_of_moving mX, oX⟩ n.lt.le]
  simp only [Vars.New.q, X, Y, A, u, D]; ring

theorem quot_sub_le (a s) (l : 0 ≤ μ) (p : 0 < δ) : ∀ᶠ b in P.poles, P.quot ι x v t b a - P.quot ι x v t b (a - μ) +
    s * (P.h0 x (P.bot : L.Sub ι) P.top a - P.h0 x (P.bot : L.Sub ι) P.top (a - μ)) ≤ μ * P.h0 v (P.bot : L.Sub ι) P.top s + δ := by
  have e (u) := (Vars.form_apply (P.fin_bot (ι := ι)).fin P.has_bot.le_ambient_pow u).symm
  have k := m.tendsto_bot ι x v t e
  filter_upwards [eventually_poles ((P.vars.lifts (P.probe x)).quot_sub_le (P.isSubbundlePair_bot_top ι x) (m.steps ι x v (.inl rfl)) (m.steps ι x v (.inr rfl))
    (p := 1) (by simp) (fun _ => t) (s := s - P.form v) (B := P.h0 v (P.bot : L.Sub ι) P.top s) l
    (fun _ => by
      convert (k.sub (k.comp (tendsto_atTop_add_const_right _ (-μ) tendsto_id))).add_const (μ * P.vars.deg (P.probe v) (P.bot : L.Sub ι)) using 2
      · simp only [Function.comp, id, ← sub_eq_add_neg, e]; ring
      · simp)
    (fun S h l l' => by simpa [Piece.h0] using Vars.le_h0 (P.isSubbundlePair_bot_top ι v) ((Vars.mix_C.1 h).2.2 ()) l l' (s - P.form v)) (a - P.form x) p)] with b h
  simp only [univ_unique, sum_singleton, Pi.one_apply, quot, Piece.h0, sub_right_comm a μ] at h ⊢
  linarith

theorem le_quot (e : P.IsChern g) {s : ℝ}
    (k : ∀ N, ∑ i ∈ range N, (P.h1 v (P.bot : L.Sub ι) P.top (i + s) + P.h1 x (P.bot : L.Sub ι) P.top (a + (i + 1))) ≤ B) (p : 0 < δ) :
    ∀ᶠ b in P.poles, P.euler ι x v t g - a * P.ht v (P.top : L.Sub ι) - s * P.h1 x (P.bot : L.Sub ι) P.top a - B - δ ≤ P.quot ι x v t b a := by
  have e₀ (u) := (Vars.form_apply (P.fin_bot (ι := ι)).fin P.has_bot.le_ambient_pow u).symm
  have e₁ (u) : P.vars.deg (P.probe u) (P.top : L.Sub ι) = (P.vars.form P.probe (P.bot : L.Sub ι) + (Nat.card ι * P.size) • g) u := by
    have h := P.fin_hi.ht_pow (ι := ι) u
    have b : (P.bot : L.Sub Unit) = P.lo := by ext; simp [Unique.forall_iff]
    simp only [Piece.ht, Piece.rk, b, rk_pow] at h
    rw [Form.add_apply, Form.smul_apply, ← e₀]; linear_combination Nat.card ι * e u - h
  have t₀ := m.tendsto_q ι x v t (.inl rfl) e₀
  have t₁ := m.tendsto_q ι x v t (.inr rfl) e₁
  rw [← e₀] at t₀
  rw [← e₁] at t₁
  have y := m.steps ι x v (.inl rfl)
  have y' := m.steps ι x v (.inr rfl)
  filter_upwards [eventually_poles ((P.vars.lifts (P.probe x)).le_quot (P.isSubbundlePair_bot_top ι x) y y' (fun _ => t) (a := a - P.form x) (s := fun i => i + s - P.form v) (B := B)
    (t₀.congr (by simp [Vars.mix_d])) (t₁.congr (by simp [Vars.mix_d])) ⟨fun _ _ l => by gcongr, .of_forall fun N => le_trans (sum_le_sum fun i _ =>
      add_le_add ((P.vars.mix ι _).hn.h1_le ⟨y.price.mem, y'.price.mem, P.bot_le_top⟩ fun S h l l' => by
        have := Vars.le_h0 (P.isSubbundlePair_bot_top ι v) ((Vars.mix_C.1 h).2.2 ()) l l' (i + s - P.form v)
        simp only [Vars.mix_d, univ_unique, sum_singleton, Piece.h1]
        linarith [Vars.h0_sub_h1 (x := P.probe v) (P.has_bot (ι := ι)).sh P.has_top.sh (i + s - P.form v)])
      (by simp [Piece.h1, sub_add_eq_add_sub])) (k N)⟩ p)] with b h
  have d := Vars.h0_sub_h1 (x := P.probe x) (P.has_bot (ι := ι)).sh P.has_top.sh (a - P.form x)
  simp only [Vars.mix_d, univ_unique, sum_singleton, Nat.cast_zero, quot, euler, disc, Piece.ht, Piece.rk, Piece.h0, Piece.h1, e₁, e₀, Form.add_apply, Form.smul_apply,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, real_inner_smul_left, Form.chernForm_apply, norm_add_sq_real, rk_pow, size,
    real_inner_comm (g.kappa x v) t] at h d ⊢
  linear_combination h + P.form v * d

theorem quot_le {s : ℝ} (k : ∀ N, ∑ i ∈ range N, (P.h0 v (P.bot : L.Sub ι) P.top (-(i + s)) + P.h0 x (P.bot : L.Sub ι) P.top (a - (i + 1))) ≤ B)
    (p : 0 < δ) : ∀ᶠ b in P.poles, P.quot ι x v t b a ≤ s * P.h0 x (P.bot : L.Sub ι) P.top a + B + δ := by
  filter_upwards [((P.tendsto_h0 ι x a).const_mul (s + P.form v)).eventually_le_const (lt_add_of_pos_right _ p), mem_inf_of_right (mem_principal_self _),
    (tendsto_comap.mono_left inf_le_left).eventually_gt_atTop (P.form x - a - P.vars.ν (P.vars.lift (P.probe x)))] with b h o large
  have d := P.vars.lifts (P.probe x)
  obtain ⟨S₁, c₁, o₁⟩ := Sited.exists_fixed P.lo
  obtain ⟨S₂, c₂, o₂⟩ := Sited.exists_fixed P.hi
  obtain ⟨S₃, c₃, o₃⟩ := Sited.exists_fixed b.B
  obtain ⟨F, dis, lt, n⟩ := d.fits.wide.exists_new (c₁.union (c₂.union c₃)) (a - P.form x + b.order + P.vars.ν (P.vars.lift (P.probe x)))
  replace n := n _ (by linarith) lt
  simp only [Set.disjoint_union_left] at dis
  replace o₁ : On F.sitesᶜ P.lo := ⟨_, dis.1.subset_compl_right, c₁, o₁⟩
  replace o₂ : On F.sitesᶜ P.hi := ⟨_, dis.2.1.subset_compl_right, c₂, o₂⟩
  replace o₃ : On F.sitesᶜ b.B := ⟨_, dis.2.2.subset_compl_right, c₃, o₃⟩
  obtain ⟨q, e⟩ := m.on_axis ι x v t o n o₁ o₂ o₃
  have l := d.h0_pole_le (P.isSubbundlePair_bot_top ι x) (off_pow ι o) n rfl (Class.pow _ o₁) (Class.pow _ o₂) o₃ (P.isSubbundlePair_bot_top ι v) t (s := fun i => P.form v + (i + s)) (B := B)
    ⟨fun _ _ l => by gcongr, .of_forall fun N => le_trans (sum_congr rfl fun i _ => by simp only [Piece.h0, Nat.cast_succ]; ring_nf).le (k N)⟩ q.right
  rw [show -(P.form v + ((0 : ℕ) + s)) = -s - P.form v by push_cast; ring] at l
  have z := mul_nonneg F.width_pos.le (show 0 ≤ n.vars.h1 _ _ _ (-s - P.form v) from h1_nonneg (evaluated q) _)
  linarith [e a rfl (-s)]

end Moderate
end Piece

namespace Spot
variable (σ : Spot c U) (ι) (v : U) (t : c.spectrum.N)

def centredSectionsH0 (s : ℝ) : ℝ := 2 * σ.F.width * σ.vars.h0 (Function.update (σ.P.probe v) σ.F t) (σ.sec (σ.P.bot : L.Sub ι)) (σ.sec σ.P.top) (s - σ.P.form v)
def centredSectionsH1 (s : ℝ) : ℝ := 2 * σ.F.width * σ.vars.h1 (Function.update (σ.P.probe v) σ.F t) (σ.sec (σ.P.bot : L.Sub ι)) (σ.sec σ.P.top) (s - σ.P.form v)

omit [c.spectrum.Growth] in
theorem sec_bot : σ.sec (σ.P.bot : L.Sub ι) = σ.F.Γ (σ.P.vars.ev σ.D σ.P.bot) ⊓ (σ.F.T σ.w).pow ι := by rw [sec, movingSubsheaf, Pole.sheaf, sup_inf_self]

theorem subquotient_sections_bot_top (m : σ.P.Moderate) : σ.vars.IsFiniteDegreeSubquotient (Function.update (σ.P.probe v) σ.F t) (σ.sec (σ.P.bot : L.Sub ι)) (σ.sec σ.P.top) :=
  σ.sec_bot ι ▸ (m.on_axis ι σ.x v t ⟨_, σ.subset, σ.on_lo, σ.on_hi, σ.pole_off⟩ σ.new (On.mono σ.on_lo σ.disjoint.subset_compl_right)
    (On.mono σ.on_hi σ.disjoint.subset_compl_right) σ.pole_on).1

theorem centredSectionsH0_le_of_sum_le (m : σ.P.Moderate) (e : σ.w = σ.width a) {s : ℕ → ℝ} (mono : Monotone s) (k : ∀ᶠ N in atTop,
    ∑ i ∈ range N, (σ.P.h0 v (σ.P.bot : L.Sub ι) σ.P.top (-s i) + (s (i + 1) - s i) * σ.P.h0 σ.x (σ.P.bot : L.Sub ι) σ.P.top (a - (i + 1))) ≤ B) :
    σ.centredSectionsH0 ι v t (-s 0) ≤ B := by
  rw [centredSectionsH0, sec_bot, ← neg_add']
  exact σ.lifts.h0_pole_le (σ.P.isSubbundlePair_bot_top ι σ.x) (Piece.off_pow ι ⟨_, σ.subset, σ.on_lo, σ.on_hi, σ.pole_off⟩) σ.new e
    (Class.pow _ (On.mono σ.on_lo σ.disjoint.subset_compl_right)) (Class.pow _ (On.mono σ.on_hi σ.disjoint.subset_compl_right)) σ.pole_on (σ.P.isSubbundlePair_bot_top ι v) t
    (s := fun i => s i + σ.P.form v) ⟨mono.add_const _, k.mono fun N => le_trans (sum_congr rfl fun i _ => by simp only [Piece.h0]; ring_nf).le⟩ (σ.subquotient_sections_bot_top ι v t m).right

end Spot

variable (ι) in
theorem Piece.Moderate.quot_le_sec {P : Piece c U} (m : P.Moderate) (x v t a) (p : 0 < δ) : ∀ᶠ b in P.poles, ∀ σ : Spot c U,
    σ.P = P → σ.x = x → σ.pole = b → σ.w = σ.width a → P.quot ι x v t b a ≤ σ.centredSectionsH0 ι v t 0 - σ.centredSectionsH1 ι v t 0 + δ := by
  filter_upwards [((P.tendsto_h0 ι x a).const_mul (P.form v)).eventually_le_const (lt_add_of_pos_right _ p)]
  rintro _ h σ rfl rfl rfl w
  have e := (m.on_axis ι σ.x v t ⟨_, σ.subset, σ.on_lo, σ.on_hi, σ.pole_off⟩ σ.new (On.mono σ.on_lo σ.disjoint.subset_compl_right)
    (On.mono σ.on_hi σ.disjoint.subset_compl_right) σ.pole_on).2 a w 0
  rw [← σ.sec_bot ι, mul_sub] at e
  change σ.centredSectionsH0 ι v t 0 - σ.centredSectionsH1 ι v t 0 = _ at e
  linarith

end GaussianFoundations.Points.Construction.Flat
