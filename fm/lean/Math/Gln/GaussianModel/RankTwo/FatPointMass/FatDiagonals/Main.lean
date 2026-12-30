import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Termination
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.ScaleInvariance
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Base

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails Filter Topology

namespace Diagonal.IsGood
variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {F X : ℕ → Sys (Fun K.k)} {c x θ η ε : ℝ} {R : Set Site} {𝒲 : Filter (MovingFatPoint₂ O B u)} {D : Diagonal O B u}
  (h : D.IsGood 𝒲)
include h

theorem «over» (x : (K.scaled u).Line X) : ∀ᶠ y in 𝒲.curry (hyperfilter ℕ), (D.jets y.1 y.2 (X y.2)).Over K.S.V.const K.S.V.field := by
  filter_upwards [h.gen x one_half_pos] with ⟨T, n⟩ g
  obtain ⟨N, A, S, -, _, _, _, e⟩ := (X n).exists_off (D.pt T n).countable
  simp only [← e] at g ⊢
  rw [D.gives T n g.source g.kernel (by sites) (by sites), Sys.over_sys]
  exact ⟨Class.inf _ (Pt.part_mem _) g.source, Pt.value_mem _ g.source g.kernel, by linarith [g.bounds g.source le_rfl, mul_pos (D.pt T n).mass_pos g.pos]⟩

theorem link [𝒲.NeBot] {α : Type} {s : Finset α} {Y : α → ℕ → _} (pure : ∀ i ∈ s, D.IsPure 𝒲 R (Y i) c θ) (r : R.Countable) (oY : ∀ i ∈ s, ∀ n, On R (Y i n))
    (off : ∀ n, Disjoint (D.S n) R) (θ1 : θ ≤ 1) (η0 : 0 < η) (η1 : η ≤ θ / 8) (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) (f : (K.scaled u).Box F fun _ => x) (y : (K.scaled u).Line X)
    (l : ∀ i, 3 * width O B + (K.scaled u).deg X i ≤ η ^ 2 / 12 * x) : ∀ᶠ T in 𝒲, ∃ (S : ℕ → Set Site) (N A V : ℕ → _),
      (∀ n, (S n).Countable ∧ Disjoint R (S n) ∧ On (S n) (N n) ∧ On (S n) (A n) ∧ On (S n) (V n) ∧ sys (N n) (A n) = own T n * F n) ∧
      (∀ᶠ n in hyperfilter ℕ, V n ≤ N n ∧ D.jets T n (F n) = sys (N n) (V n)) ∧ ∀ᶠ T₂ in 𝒲, ∀ U : ℕ → Set Site, (∀ n, (U n).Countable) → ∀ᶠ T₃ in 𝒲,
        ∀ᶠ n in hyperfilter ℕ, ∃ (S' : Set Site) (N' A' V' : _), (S'.Countable ∧ Disjoint (U n) S' ∧ On S' N' ∧ On S' A' ∧ On (S n ∪ S') V') ∧ K.S.V.field V' ∧
          V' ≤ N n ⊓ N' ∧ sys N' A' = own T₃ n * X n ∧ Link K.S.V.const s (Y · n) c (4 * θ) (9 * η) (4 * ε) (T₃.frame.κ n / T.frame.κ n) S' (N n) (A n) (V n) N' A' V'
            (D.jets T₂ n (F n * (own T n * F n))) := by
  have w := @width_pos _ O B
  filter_upwards [eventually_curry_iff.1 (h.gen f.line ε0), h.later (f.line.mul y) ε0, h.le (fatPointFilter_off fun n => (D.countable n).union r)] with T gen later oT
  replace oT (n) : Disjoint (T.pt n).sites _ := oT n
  choose G G' S cS dS oG oG' eG using fun n => (F n).exists_off ((D.pt T n).countable.union r)
  simp only [← eG] at gen
  refine ⟨fun n => (D.pt T n).sites ∪ S n, fun n => (D.pt T n).part ⊓ G n, fun n => (T.probe n).kernel ⊔ G' n, fun n => (D.pt T n).value (G n) (G' n), fun n => ?_,
    gen.mono fun n g => ⟨D.tight T n g.source _, eG n ▸ D.gives T n g.source g.kernel (by sites [dS n, oG n]) (by sites [dS n, oG' n])⟩, ?_⟩
  · have ⟨_, _, _, _, _⟩ := D.facts T n
    have := dS n; have := oG n; have := oG' n; have := oT n; have := off n
    dsimp only
    exact ⟨(D.pt T n).countable.union (cS n), by sites, by sites, by sites, by apart, by rw [← Cut.sys_mul (by sites), eG]; rfl⟩
  have first := (line_scaled_fatPoint T).mul f.line
  filter_upwards [h.covers f first y η0 (by linarith) fun i => by linarith [l i]] with T₂ covers U cU
  have c' (n) := (((D.pt T n).countable.union r).union (cS n)).union (cU n)
  choose H H' W cW dW oH oH' eH using fun n => (X n).exists_off (c' n)
  filter_upwards [eventually_curry_iff.1 (covers.and ((h.gen (first.mul y) ε0).and (curry_le h.le (later.and ((Plain.line (first.mul y)).gen (mul_pos ε0 D.pos)))))),
    h.le (fatPointFilter_off fun n => (c' n).union (cW n)),
    (eventually_all_finset s).2 fun i m => h.share (pure i m) r (oY i m) off (by linarith) θ1 f ((line_scaled_fatPoint T).mul y) fun i => by
      have := f.even.nonneg i
      grw [Varieties.deg_mul (line_scaled_fatPoint T).rational y.rational, deg_scaled_fatPoint_le_width, ← η1]; linarith [l i]] with T' all o share
  have data (n) : Disjoint ((D.pt T' n).sites ∪ R) ((T.pt n).sites ∪ S n ∪ W n) ∧ On ((T.pt n).sites ∪ S n ∪ W n) ((D.pt T n).part ⊓ G n ⊓ H n) ∧
      On ((T.pt n).sites ∪ S n ∪ W n) ((T.probe n).kernel ⊔ G' n ⊔ H' n) ∧ sys ((D.pt T n).part ⊓ G n ⊓ H n) ((T.probe n).kernel ⊔ G' n ⊔ H' n) = F n * (own T * X) n := by
    obtain ⟨⟨_, _, _, _, _⟩, _, _, _, _, _⟩ := And.intro (D.facts T n) (D.facts T' n)
    have := dS n; have := oG n; have := oG' n; have := oT n; have := dW n; have := oH n; have := oH' n; have : Disjoint (T'.pt n).sites _ := o n
    exact ⟨by sites, by sites, by sites, by rw [← Cut.sys_mul (by sites), ← Cut.sys_mul (by sites), eG, eH, mul_assoc, mul_left_comm]; rfl⟩
  filter_upwards [all, gen, y.over, (eventually_all_finset s).2 fun i m => share i m _ _ _ fun n => ⟨((T.pt n).countable.union (cS n)).union (cW n), data n⟩]
    with n ⟨covers, g', later, whole⟩ g ov share
  obtain ⟨⟨_, _, _, _, _⟩, _, _, _, _, _⟩ := And.intro (D.facts T n) (D.facts T' n)
  have := dS n; have := oG n; have := oG' n; have := oT n; have := dW n; have := oH n; have := oH' n; have : Disjoint (T'.pt n).sites _ := o n
  have ⟨kH, fH, pH⟩ := Sys.over_sys.1 (eH n ▸ ov)
  have mass := D.mass_mul_excess_part_kernel_eq T n T'
  rw [mul_assoc, mul_left_comm, Pi.mul_apply, ← (data n).2.2.2] at g' whole
  have swap (C) : C ⊓ ((D.pt T' n).part ⊓ H n) = (D.pt T' n).part ⊓ (C ⊓ H n) := inf_left_comm ..
  have b := g'.bounds g'.source le_rfl
  have pos := mul_pos (D.pt T' n).mass_pos g'.pos
  have large := mul_le_mul_of_nonneg_left (b.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ε1 pos.le))) ε0.le
  refine ⟨(T'.pt n).sites ∪ W n, (D.pt T' n).part ⊓ H n, (T'.probe n).kernel ⊔ H' n, _, ⟨(T'.pt n).countable.union (cW n), by sites, by sites, by sites, ?_⟩,
    (D.pt T' n).value_mem g'.source g'.kernel, swap _ ▸ D.tight T' n g'.source _, by rw [← Cut.sys_mul (by sites), eH]; rfl, ?_, ?_, ?_, fun C k l _ sum => ?_, ?_⟩
  · apart
  · replace later := later (N := G n ⊓ H n) (A := G' n ⊔ H' n) (by rw [← Cut.sys_mul (by sites), eG, eH]; rfl) (by sites) (by sites)
    rw [← Cut.excess_inf_sup_of_indep (by sites), ← inf_assoc, ← sup_assoc] at later
    grw [swap, swap, (D.pt T n).value_le g.source g.kernel kH fH le_rfl, inf_comm (D.pt T' n).part (Pt.value ..), later]
    linarith [mul_pos ε0 pos]
  · have := T.frame.isPad.unit_pos n; have := T'.frame.isPad.unit_pos n; have := D.excess_part_kernel_pos T' n
    have a := g.bounds g.source le_rfl
    have e : exc ((D.pt T n).part ⊓ G n ⊓ H n) ((T.probe n).kernel ⊔ G' n ⊔ H' n) =
        exc (D.pt T n).part (T.probe n).kernel * exc (G n) (G' n) * exc (H n) (H' n) := by rw [Cut.excess_inf_sup_of_indep (by sites), Cut.excess_inf_sup_of_indep (by sites)]
    rw [e] at b large
    rw [swap, Cut.excess_inf_sup_of_indep (B := H' n) (by sites), abs_le]
    set ρ := T'.frame.κ n / T.frame.κ n * exc (D.pt T' n).part (T'.probe n).kernel * exc (H n) (H' n)
    exact ⟨by linear_combination b.2 + ρ * a.1 + 4 * large - (1 + ε) * exc (G n) (G' n) * exc (H n) (H' n) * mass,
      by linear_combination b.1 + ρ * a.2 + 4 * large + (1 - ε) * exc (G n) (G' n) * exc (H n) (H' n) * mass⟩
  · rwa [swap, sup_left_comm]
  · have := whole.spans g'.source (Class.inf _ k kH) le_rfl (inf_le_inf_right _ l) ((inf_le_inf_right _ sum).trans (by rw [Indep.sup_inf (R' := C) (by sites) (by sites)]; order))
    rw [swap, swap]
    refine (excess_mono₃ le_rfl (sup_le_sup_right le_sup_left _)).trans (this.trans ?_)
    rw [show (D.pt T' n).mass = D.μ * (T'.pt n).mass from rfl] at large
    linarith
  · rwa [Pi.mul_apply, mul_assoc, mul_left_comm (own T n), ← Pi.mul_apply (own T) X, ← (data n).2.2.2, D.gives T' n g'.source g'.kernel (by sites) (by sites), ← swap] at covers

end Diagonal.IsGood

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {s : ℝ}

theorem exists_zoom (s) {X : (Fun (ground S).k).Sub Unit} (f : S.surf.V.field X) : ∃ Y, zoom S s Y = X := by
  obtain ⟨Y, -, rfl⟩ := f
  exact ⟨S.act (.of s s)⁻¹ Y, by simp [zoom]⟩

theorem const_zoom (s) (X : (Fun (ground S).k).Sub Unit) : S.surf.V.const X ↔ ∃ Y, S.const Y ∧ zoom S s Y = X :=
  ⟨fun ⟨Y, c, e⟩ => ⟨S.act (.of s s)⁻¹ Y, by simpa, by simpa [zoom] using e⟩, fun ⟨_, c, e⟩ => ⟨_, S.const_act _ c, e⟩⟩

theorem exists_tilt_zoom {Λ e : ℝ} (l : 0 ≤ Λ) (p : 0 < e) : ∃ τ ≥ 0, ∀ {s X}, 0 < s → Sys.Over X S.surf.V.const S.surf.V.field →
    (∀ i, (S.surf.V.height i).tilt X (τ * s) ≤ e * s) → ∃ Y : Sys Ω, (zoom S s).sysMap Y = X ∧ Y.Over S.const ⊤ ∧ ∀ i, (S.height i).tilt Y Λ ≤ 3 * e := by
  obtain ⟨τ, τ0, h⟩ := Scale.exists_tilt_act_le S (Λ := Λ + 1) (by positivity) p
  refine ⟨τ, τ0, fun {s X} s0 x low => ?_⟩
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨n, a, pos⟩ := Sys.over_sys.1 x
  obtain ⟨⟨N, k, rfl⟩, A, rfl⟩ := And.intro ((const_zoom S s _).1 n) (exists_zoom S s a)
  have o : (sys N A).Over S.const ⊤ := Sys.over_sys.2 ⟨k, trivial, by simpa using pos⟩
  have e (i) : (S.height i).tilt ((S.act (.of s s)).sysMap (sys N A)) (τ * s) / s ≤ e := by
    refine (div_le_iff₀ s0).2 (le_of_eq_of_le ?_ (low i))
    rw [SitedFieldEmbedding.sysMap_sys, Height.tilt_sys _ trivial trivial, Height.tilt_sys _ (S.surf.V.le n) a]
    simp [zoom, S.surf_height]; rfl
  specialize @h (.of s s)⁻¹ s⁻¹ s _ s0 (by simp [Member.scale_diag, s0]) (S.over_act (m := .of s s).2 o)
  simp only [S.act_act_sys, mul_inv_cancel, S.act_one_sys, inv_mul_cancel₀ s0.ne', div_one, mul_one] at h
  refine ⟨_, SitedFieldEmbedding.sysMap_sys .., o, fun i => ((S.height i).tilt_mono _ l (by simp)).trans <|
    (Finset.single_le_sum (fun i _ => (S.height i).tilt_nonneg _ (by positivity)) (Finset.mem_univ i)).trans (h.trans ?_)⟩
  rw [Fin.sum_univ_two]; linarith [e 0, e 1]

theorem exists_formulas (𝒜 : Finset (Ω.Sub Unit)) {ζ : ℝ} (p : 0 < ζ) : ∃ 𝒴 : Finset (Ω.Sub Unit), ⊥ ∈ 𝒴 ∧ (∀ Y ∈ 𝒴, S.Formula Y ∧ Y ≠ ⊤) ∧
    ∀ B ∈ 𝒜, B ≠ ⊤ → ∃ Y ∈ 𝒴, dist B Y ≤ ζ * exc ⊤ Y := by
  classical
  have (B : Ω.Sub Unit) (ne : B ≠ ⊤) : ∃ Y, (S.Formula Y ∧ Y ≠ ⊤) ∧ dist B Y ≤ ζ * exc ⊤ Y := by
    obtain ⟨ε, e, h⟩ := Metric.eventually_nhds_iff.1 <| (eventually_ne_nhds ne).and <| ContinuousAt.eventually_lt (f := dist B) (g := fun Y => ζ * exc ⊤ Y)
      (by fun_prop) (by fun_prop) (dist_self B ▸ mul_pos p (excess_top_pos ne))
    obtain ⟨Y, f, d⟩ := S.exists_formula B e
    rw [dist_comm] at d
    exact ⟨Y, ⟨f, (h d).1⟩, (h d).2.le⟩
  choose! Y f d using this
  exact ⟨insert ⊥ ((𝒜.erase ⊤).image Y), by simp, Finset.forall_mem_insert .. |>.2 ⟨⟨Class.bot _, fun e => by simpa [rk_bot] using congrArg rk e⟩,
    Finset.forall_mem_image.2 fun B m => f B (Finset.ne_of_mem_erase m)⟩, fun B m n => ⟨_, by grind, d B n⟩⟩

variable {S} in
theorem extends_mono {T₀ T₁ t t' a a' ε 𝒜 c θ θ' K K'} {O : Descent.Base S T₀ t a ε} {O' : Descent.Base S T₁ t' a' ε} (h : O.Extends 𝒜 c θ K O' K') (l : θ ≤ θ') :
    O.Extends 𝒜 c θ' K O' K' := { h with
  share_le B m C k le s := (h.share_le B m C k le s).trans (mul_le_mul_of_nonneg_right l (mul_nonneg (exc_nonneg ..) (sub_nonneg.2 (rk_le_one _))))
  le_share C k le o s := (h.le_share C k le o s).trans' (mul_le_mul_of_nonneg_right (by linarith) (exc_nonneg ..)) }

theorem _root_.RankTwoForms.GenericSurface.hasDiagonals (m : S.HasMass) (colength : Mass.HasColength S) : Descent.HasDiagonals S := by
  have top : Tendsto (fun n : ℕ => n) (hyperfilter ℕ) atTop := Nat.hyperfilter_le_atTop
  have tiny (a) {b : ℝ} (p : 0 < b) : ∀ᶠ δ in 𝓝[>] 0, a * δ ≤ b := ((tendsto_id.const_mul a).eventually_le_const (by simpa)).filter_mono nhdsWithin_le_nhds
  have same (s) (Y : Ω.Sub Unit) : lift (origin m) s Y = zoom S s Y := by simp [lift, zoom, Origin.emb]
  have box (x : ℕ) : ((ground S).scaled fun n => n).Box ((axis S (fun n => n) 0 * axis S (fun n => n) 1) ^ x) fun _ => x := by
    convert Varieties.Stable.box_pow ((box_axis S _ 0).mul (box_axis S _ 1)) x using 2 with i; fin_cases i <;> simp
  obtain ⟨B, 𝒲, C, C0, diagonal⟩ := exists_diagonal (origin m) colength top (box_axis S _)
  intro θ' p
  obtain ⟨θ, θ0, θ1, θθ⟩ := (eventually_mem_nhdsWithin.and ((tiny 1 one_pos).and (tiny 16 p))).exists
  obtain ⟨c, c0, diagonal⟩ := diagonal θ θ0
  refine ⟨c / 16, by positivity, fun e e0 => ?_⟩
  replace e0 := exists_split e0 3; obtain ⟨e, rfl, e0⟩ := e0
  filter_upwards [self_mem_nhdsWithin, tiny 4 one_pos, tiny (8 * C) e0] with a (a0 : 0 < a) a1 ae δ δ0
  obtain ⟨η, (η0 : 0 < η), ηθ, ηδ⟩ := (eventually_mem_nhdsWithin.and ((tiny 8 θ0).and (tiny 18 δ0))).exists
  filter_upwards [Ioo_mem_nhdsGT (show 0 < η ^ 2 / 12 * a by positivity)] with a' ⟨a0', aa⟩ T₀ 𝒜 t c₀ on ε ε0 Λ Λ0
  obtain ⟨ζ, (ζ0 : 0 < ζ), ζθ, ζc, ζε, ζδ⟩ := (eventually_mem_nhdsWithin.and ((tiny 16 θ0).and ((tiny 24 c0).and ((tiny 16 ε0).and (tiny 8 δ0))))).exists
  obtain ⟨𝒴, bot, formula, dense⟩ := exists_formulas S 𝒜 (mul_pos four_pos ζ0)
  obtain ⟨R, cR, oR⟩ := Site.exists_large ((eventually_all_finset 𝒴).2 fun Y _ => eventually_on Y)
  obtain ⟨τ, τ0, unzoom⟩ := exists_tilt_zoom S Λ0 e0
  obtain ⟨r, ⟨D, good, off, low, pure⟩, base, base', r0, r1, far⟩ := ((diagonal 𝒴 _ (c₀.union cR) (fun Y i => ⟨(formula Y i).1, (formula Y i).2, On.inr (oR Y i)⟩) τ τ0 _
    (half_pos e0)).and_eventually <| (eventually_base m B top a0 ε0).and <| (eventually_base m B top a0' ε0).and <| (eventually_gt_atTop 0).and <|
      (eventually_ge_atTop (1 / a)).and (eventually_ge_atTop ((3 * width (origin m) B + 1) / (η ^ 2 / 12 * a - a')))).exists
  rw [div_le_iff₀' (by linarith)] at r1 far
  have x0 : 0 < ⌈a * r⌉₊ := by positivity
  have x1 : ⌈a * r⌉₊ ≤ 2 * (a * r) := by linarith [Nat.ceil_lt_add_one (mul_pos a0 r0).le]
  have small {Q} {x : ℕ} (q : ((ground S).scaled _).Line Q) (d) (x0 : 0 < x) (x1 : x ≤ 4 * (a * r)) := eventually_curry_iff.1 <|
    ((good.over (q.mul (box x).line)).and ((low q d x0 (by nlinarith)).and (curry_le good.le (terms_snd (eventually_unit (K := ground S) top))))).mono
      fun y ⟨o, t, u, p⟩ => unzoom (mul_pos r0 p) o fun i => by
        have := t i
        grw [u, x1, mul_assoc τ] at this
        exact this.trans (by linear_combination r * y.2 / 2 * ae)
  obtain ⟨T, ⟨U, N, A, V, data, jets, link⟩, base, first⟩ := ((good.link pure (c₀.union cR) (fun Y i _ => SitedFieldEmbedding.on _ (On.inr (oR Y i))) off (by linarith) η0 (by linarith) ζ0
    (by linarith) (box ⌈a * r⌉₊) (box ⌈a' * r⌉₊).line fun i => by
      grw [(box _).even.deg_eq, ← Nat.le_ceil (a * r)]; linarith [Nat.ceil_lt_add_one (mul_pos a0' r0).le]).and
        (Eventually.and (good.le (base fun _ => t)) (small .one (by simp [width_pos.le]) x0 (by linarith)))).exists
  obtain ⟨T₂, link, second⟩ := (link.and (small (x := ⌈a * r⌉₊ + ⌈a * r⌉₊) (line_scaled_fatPoint T) (deg_scaled_fatPoint_le_width T) (by positivity) (by push_cast; linarith))).exists
  by_contra! never
  have : Nonempty {U : Set Site // U.Countable} := ⟨_, c₀⟩
  obtain ⟨bad, worst⟩ := skolem.1 <| show ∀ᶠ n : ℕ in hyperfilter ℕ, ∃ p : {U : Set Site // U.Countable} × Finset (Sys Ω), letI σ := zoom S (r * n)
      ∃ (O : Descent.Base S T₀ t a ε) (A₀ K J W : _), (σ O.N = N n ∧ σ A₀ = A n ∧ σ K = V n) ∧
        σ.sysMap J = D.jets T₂ n ((own T * (axis S (fun n => n) 0 * axis S (fun n => n) 1) ^ (⌈a * r⌉₊ + ⌈a * r⌉₊)) n) ∧
        (U n ⊆ O.T ∧ Disjoint R O.T ∧ T₀ ∪ O.T ∪ W ∪ R ⊆ p.1 ∧ On O.T A₀ ∧ On O.T K) ∧ O.κ = T.frame.κ n * r ^ 2 ∧ K ≤ O.N ∧ 0 < exc O.N K ∧
        dist (O.N ⊓ O.A) (O.N ⊓ A₀) ≤ 4 * ζ * exc O.N A₀ ∧ ∀ (O' : Descent.Base S (T₀ ∪ O.T ∪ W) p.2 a' ε) K', O.Extends 𝒜 (c / 16) θ' K O' K' →
          ¬Sys.Covers S.const δ J (sys (O.N ⊓ O'.N) K') by
    filter_upwards [jets, base _ (mul_pos four_pos ζ0), first, second, ((line_scaled_fatPoint T).mul (box ⌈a * r⌉₊).line).over] with n jets base ⟨X, eX, oX, tX⟩ ⟨J, eJ, oJ, tJ⟩ o
    obtain ⟨cU, dU, oN, oA, oV, eq⟩ := data n
    rw [one_mul, jets.2] at eX
    rw [Pi.mul_apply, ← eq] at o
    have ⟨kN, fA, _⟩ := Sys.over_sys.1 o
    obtain ⟨N₀, e₁⟩ := exists_zoom S (r * n) (S.surf.V.le kN)
    obtain ⟨A₀, e₂⟩ := exists_zoom S (r * n) fA
    obtain ⟨K, e₃⟩ := exists_zoom S (r * n) (Sys.over_sys.1 (eX ▸ over_zoom S oX _)).2.1
    simp only [← e₁, ← e₂, ← e₃, ← SitedFieldEmbedding.sysMap_sys, SitedFieldEmbedding.on_iff] at oN oA oV eq eX
    obtain rfl := zoom_injective S _ eX
    obtain ⟨O, sub, rfl, unit, near⟩ := base N₀ A₀ _ _ (c₀.union cR) cU dU oN oA eq
    have := O.off
    obtain ⟨W, t', cW, h⟩ := never { O with off := by sites } K J (On.mono oV sub) (by simpa using oX.pos) oJ fun i => ⟨tX i, tJ i⟩
    exact ⟨(⟨_, ((c₀.union O.countable).union cW).union cR⟩, t'), { O with off := by sites }, A₀, K, J, W, ⟨e₁, e₂, e₃⟩, eJ,
      ⟨sub, this.mono_left Set.subset_union_right, subset_rfl, On.mono oA sub, On.mono oV sub⟩, unit, by simpa [← e₁, ← e₃] using jets.1, by simpa using oX.pos, near, h⟩
  obtain ⟨T₃, link, base⟩ := ((link _ fun n => (bad n).1.2).and (good.le (base' fun n => (bad n).2))).exists
  obtain ⟨n, ⟨O, A₀, K, J, W, ⟨e₁, e₂, e₃⟩, eJ, ⟨lU, dR, lW, oA₀, oK⟩, unit, le, pos, near, h⟩, ⟨S', N', A', V', ⟨cS, dS, oN, oA, oV⟩, fV, le', eq, link⟩, base, o⟩ :=
    (worst.and (link.and ((base _ (mul_pos four_pos ζ0)).and ((line_scaled_fatPoint T₃).mul (box ⌈a' * r⌉₊).line).over))).exists
  rw [Pi.mul_apply, ← eq] at o
  have ⟨kN, fA, _⟩ := Sys.over_sys.1 o
  obtain ⟨N', rfl⟩ := exists_zoom S (r * n) (S.surf.V.le kN)
  obtain ⟨A', rfl⟩ := exists_zoom S (r * n) fA
  obtain ⟨K', rfl⟩ := exists_zoom S (r * n) fV
  simp only [← SitedFieldEmbedding.sysMap_sys, SitedFieldEmbedding.on_iff] at oN oA oV eq
  obtain ⟨O', sub, rfl, unit', near'⟩ := base N' A' _ _ (bad n).1.2 cS dS oN oA eq
  rw [pow_add, mul_left_comm] at eJ
  simp only [Pi.mul_apply] at eJ
  simp only [← e₁, ← e₂, ← e₃, ← eJ, same] at link le'
  rw [← mul_div_mul_right _ _ (pow_pos r0 2).ne', ← unit, ← unit'] at link
  have d := O.off; have d' := O'.off.mono_left lW
  have k := Link.extends (O' := { O' with off := d'.mono_left Set.subset_union_left }) (𝒜 := 𝒜) (link.comap (Y := id) _ (const_zoom S _)) (by positivity)
    (by and_intros <;> linarith) ⟨sub, d'.mono_left fun _ m => .inl (.inl (.inr m)), oA₀, oK, On.mono oA sub, On.mono oV (Set.union_subset_union lU sub)⟩ le
    (by simpa using le') pos near near' ⟨⊥, bot, rfl⟩ fun B i ne => (dense B i ne).imp fun Y y =>
      ⟨y.1, On.compl (on B i) (Set.disjoint_union_right.2 ⟨d, d'.mono_left fun _ m => .inl (.inl (.inl m))⟩).symm,
        On.compl (oR Y y.1) (Set.disjoint_union_right.2 ⟨dR, d'.mono_left Set.subset_union_right⟩).symm, y.2⟩
  exact h _ _ (extends_mono k.1 (by linarith)) (k.2.mono (by linarith))

end RankTwoForms.Diagonals
