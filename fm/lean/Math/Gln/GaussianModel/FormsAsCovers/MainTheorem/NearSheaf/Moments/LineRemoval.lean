import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.DegreesAsDerivatives
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.FarBandNodes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.Main

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter
open FormsAsCovers.Near.Copy (whole)
open Grand (HasField Fld)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss deg)
open FormsAsCovers.Infinity.True (IsFamily)
open GaussianFoundations.Ideles (Place)
open MvPolynomial (X)

variable {P Q β : Type} [Divisors Q] {d e m : ℕ} [NeZero d] {υ υ' : Q → ℝ}

section

variable [Graph.Meets e P] {b : P → β} (ρ : Q → Twin b) (S : Square b m) {T : Sheaves Q}

def HasVolume (υ υ' : Q → ℝ) (χ : T.Ob → ℝ) (O : T.Ob) (κ : ℝ) : Prop := ∀ A, IsConvex A → A ∘ ρ ∈ T.Div → ∀ i j : ℕ,
  χ (T.twist (A ∘ ρ + i • (υ ⊔ 0) + j • (υ' ⊔ 0)) O) = κ * Tests.volume (S.ext A) * i * j

def IsTop (k : ℕ) (χ : T.Ob → ℝ) (O : T.Ob) : Prop := ∀ {l : List (Q → ℝ)}, (∀ u ∈ l, u ∈ T.Div) → l.length = k → ∀ {g}, g ∈ T.Div →
  T.op (l.map X).prod χ (T.twist g O) = T.op (l.map X).prod χ O

variable {ρ S} {χ : T.Ob → ℝ} {O : T.Ob} {κ a : ℝ}

theorem HasVolume.counts (h : HasVolume ρ S υ υ' χ O κ) (dim : IsTop (e + m + 1 + 2) χ O) (t : T.IsTest (fun _ => True) a χ) (x : υ ⊔ 0 ∈ T.Div)
    (y : υ' ⊔ 0 ∈ T.Div) {g} (mem : g ∈ T.Div) : Volume.Counts ρ S (T.op (X (υ ⊔ 0) * X (υ' ⊔ 0)) χ) (T.twist g O) κ := by
  have test ζ := (thick_top.exists_op t ζ).choose_spec
  have key (l : List (Twin b → ℝ)) (acts : ∀ U ∈ l, Volume.Acts ρ T U) (j) (top : l.length + j = e + m + 1) : ∀ A, IsConvex A → A ∘ ρ ∈ T.Div →
      T.op ((l.map (X <| · ∘ ρ)).prod * (X (υ ⊔ 0) * X (υ' ⊔ 0))) χ (T.twist (A ∘ ρ) O) = (κ • deg) ((l.map S.cl).prod * S.cl A ^ j) / j.factorial := by
    induction l generalizing j with
    | nil =>
      intro A c d
      obtain rfl : j = e + m + 1 := by simpa using top
      rw [List.map_nil, List.prod_nil, one_mul, op_mul, op_line (test _) x (q := .monomial 1 (κ * Tests.volume (S.ext A))) fun i => ?_]
      · rw [Polynomial.coeff_monomial_same, List.map_nil, List.prod_nil, one_mul]; exact (mul_div_assoc ..).symm
      rw [op_line t y (q := .monomial 1 (κ * Tests.volume (S.ext A) * i)) fun j => ?_]
      · simp
      rw [← T.twist_add (nsmul_mem x i) d, ← T.twist_add (nsmul_mem y j) (add_mem (nsmul_mem x i) d), add_comm, add_comm (i • _), h A c d, Polynomial.eval_monomial, pow_one]
    | cons U l ih =>
      intro A c d
      rw [List.forall_mem_cons] at acts
      have convex {B} (c' : IsConvex B) (d' : B ∘ ρ ∈ T.Div) : T.op (X (B ∘ ρ)) (T.op ((l.map (X <| · ∘ ρ)).prod * (X (υ ⊔ 0) * X (υ' ⊔ 0))) χ) (T.twist (A ∘ ρ) O) =
          (κ • deg) ((l.map S.cl).prod * S.cl B * S.cl A ^ j) / j.factorial := by
        obtain ⟨q, value, slope⟩ := exists_binomial (κ • deg) (l.map S.cl).prod (S.cl A) (S.cl B) j
        refine (op_line (test _) d' fun n => ?_).trans slope
        rw [← value, ← T.twist_add (nsmul_mem d' n) d, ← map_nsmul S.cl, ← map_add]
        exact ih acts.2 (j + 1) (by rw [List.length_cons] at top; omega) (n • B + A)
          ((whole (Twin b)).Convex.add_mem ((whole (Twin b)).Convex.toAddSubmonoid.nsmul_mem c' n) c) (add_mem (nsmul_mem d' n) d)
      obtain ⟨B, p, q, r, s⟩ := acts.1
      have := convex q (add_mem r s)
      rw [Pi.add_comp, thick_top.op_X_add (test _).1 trivial r s] at this
      rw [convex p r, map_add, mul_add, add_mul, map_add, add_div, add_right_inj] at this
      rw [List.map_cons, List.prod_cons, mul_assoc, op_mul, this, List.map_cons, List.prod_cons, mul_comm (S.cl U)]
  intro U acts
  have := dim (l := .ofFn (U · ∘ ρ) ++ [υ ⊔ 0, υ' ⊔ 0])
    (List.forall_mem_append.2 ⟨List.forall_mem_ofFn_iff.2 fun i => (acts i).2.choose_spec.2.2.2, by simp [x, y]⟩) (by simp) mem
  have k := key (.ofFn U) (List.forall_mem_ofFn_iff.2 (acts · |>.2)) 0 (by simp) 0 (whole _).Convex.zero_mem (zero_mem _)
  simp only [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply,
    Pi.zero_comp, T.twist_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at this k
  rw [← op_mul, this, k]; rfl

end

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {pr : Q → Pair n} {𝔭 : Place (Fld n)} {η c : ℝ} {R W U U' : Q → ℝ}
  {Φ : Operator Q}

theorem res_lines (h : IsFamily pr) (a : OnBand pr η R) (b : OnBand pr η W) (loc : IsLocal (special pr 𝔭) d Φ) (x : υ ∈ units Q) (y : υ' ∈ units Q)
    (u : U ∈ (whole Q).Div) (u' : U' ∈ (whole Q).Div) (eq : ∀ p, 0 < R p → U p = (υ ⊔ 0) p ∧ U' p = (υ' ⊔ 0) p) (hc : 0 ≤ c)
    (le : ∀ p, 0 < leg pr 𝔭 p → |R p - W p| ≤ (υ ⊔ 0) p + (υ' ⊔ 0) p + c * leg pr 𝔭 p) : ∀ᶠ T in theories Q d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn (special pr 𝔭)) a χ →
      letI t := T.res (leg pr 𝔭) (Φ T (T.op (X U * X U') χ))
      T.Additive (T.LiesOn R) t ∧ ∀ K ≥ (0 : ℝ), ∀ M, T.res (K • R) t M = K * T.res (leg pr 𝔭) (T.res W (Φ T (T.op (X (υ ⊔ 0) * X (υ' ⊔ 0)) χ))) M := by
  have z := isInside_leg h 𝔭
  have both := sup_div a.div b.div
  have gap : |R - W| ∈ (whole Q).Div := sup_div (sub_mem a.div b.div) (neg_mem (sub_mem a.div b.div))
  have pt {υ} (x : υ ∈ units Q) := sup_div (Space.mem_div (unit_convex x)) (zero_mem _)
  have flat {υ} (x : υ ∈ units Q) : X (υ ⊔ 0) ∈ (whole Q).null (|R - W| ⊓ (υ ⊔ 0)) := cls_eq_zero.1 <|
    (cls_congr (v := υ) (fun p q => max_eq_left ((lt_max_iff.1 (lt_min_iff.1 q).2).resolve_right (lt_irrefl _)).le) (pt x) (Space.mem_div (unit_convex x))).trans
      (cls_flat ⟨⟨_, unit_convex x, fun _ _ => rfl⟩, _, unit_convex (neg_mem x), fun _ _ => rfl⟩ (Space.mem_div (unit_convex x)))
  have cz := Submodule.smul_mem _ c z.div
  have rest := sub_mem gap (add_mem (add_mem (pt x) (pt y)) cz)
  obtain ⟨⟨k, hk, l⟩, k', hk', l'⟩ := And.intro (a.meets 𝔭) (b.meets 𝔭)
  filter_upwards [loc.bound, loc.act, eventually_theories_of_rich (eventually_div a.div), eventually_theories_of_rich (eventually_div b.div), eventually_theories_of_rich (eventually_div both), eventually_theories_of_rich (eventually_div z.div),
    eventually_theories_of_rich (FormsAsCovers.Near.eventually_liesOn (S := special pr 𝔭) both z.div (k + k') (by positivity) fun p _ _ => by
      have := special_nonneg (pr := pr) (𝔭 := 𝔭) p
      rw [Pi.sup_apply, min_max_distrib_right]; exact max_le (by nlinarith [l p]) (by nlinarith [l' p])),
    eventually_theories_of_rich (eventually_null (ζ := X U * X U' - X (υ ⊔ 0) * X (υ' ⊔ 0)) (toChow_eq.1 (by
      simp only [map_mul, mk_X, cls_congr (eq · · |>.1) u (pt x), cls_congr (eq · · |>.2) u' (pt y)])) a.div),
    eventually_theories_of_rich (eventually_null (Ideal.mul_mem_right (X (υ' ⊔ 0)) _ (flat x)) (inf_div gap (pt x))),
    eventually_theories_of_rich (eventually_null (Ideal.mul_mem_left _ (X (υ ⊔ 0)) (flat y)) (inf_div gap (pt y))),
    eventually_theories_of_rich (eventually_null (leg_null h 𝔭) (isNode_special h 𝔭).div), eventually_theories_of_rich (eventually_away rest z.div z.nonneg fun p q => sub_nonpos.2 (le p q)),
    eventually_theories_of_rich (eventually_cover ![υ ⊔ 0, υ' ⊔ 0, c • leg pr 𝔭, |R - W| - (υ ⊔ 0 + υ' ⊔ 0 + c • leg pr 𝔭)] gap (fun i => by fin_cases i; exacts [pt x, pt y, cz, rest]) 4 fun p _ => by
      by_contra! k
      have : 4 * (|R - W| p - ((υ ⊔ 0) p + (υ' ⊔ 0) p + (c • leg pr 𝔭) p)) < _ := k 3
      linarith [show 4 * (υ ⊔ 0) p < _ from k 0, show 4 * (υ' ⊔ 0) p < _ from k 1, show 4 * (c • leg pr 𝔭) p < _ from k 2])]
    with T ⟨_, bound⟩ act dR dW dB dz meet same first second third away cover _ χ t
  have ez : T.Eff (leg pr 𝔭) := ⟨dz, z.nonneg⟩
  have eR : T.Eff R := ⟨dR, a.nonneg⟩
  have inner ζ := ((thick_liesOn _).exists_op (bound t) ζ).choose_spec
  have outer {a s} (k : T.IsTest (T.LiesOn (special pr 𝔭)) a s) := ((thick_liesOn (R ⊔ W)).exists_res ez (k.mono fun N n => meet N n.1 n.2)).choose_spec
  have move ζ {M} (m : T.LiesOn (R ⊔ W) M) : T.res (leg pr 𝔭) (Φ T (T.op ζ χ)) M = T.res (leg pr 𝔭) (T.op ζ (Φ T χ)) M :=
    (thick_liesOn _).res_congr ez (fun N x y => act t _ N (meet N x y)) m
  have left M (m : T.LiesOn R M) : T.LiesOn (R ⊔ W) M := m.mono fun _ _ => le_max_left ..
  have small M (m : T.LiesOn |R - W| M) : T.LiesOn (R ⊔ W) M := m.mono fun p _ => abs_sub_le_of_nonneg_of_le (a.nonneg p) (le_max_left ..) (b.nonneg p) (le_max_right ..)
  have test ζ := outer (bound ((thick_liesOn _).exists_op t ζ).choose_spec)
  refine ⟨((test _).mono left).1, fun K hK M => ?_⟩
  rw [res_scale eR ((test _).mono left) hK, res_comm ez ⟨dW, b.nonneg⟩]
  refine congrArg _ ((thick_top.res_congr eR (fun N _ m => ?_) trivial).trans (FormsAsCovers.Near.res_eq_of_zero thick_top eR ⟨dW, b.nonneg⟩ dB ((test _).1.mono fun _ => And.right)
    (fun N _ => cover _ ((test _).mono small).1 (fun i N m => ?_) N) trivial))
  · rw [move _ (left N m), move _ (left N m), res_op ez, res_op ez, ← sub_eq_zero]
    simpa only [map_sub, LinearMap.sub_apply, Pi.sub_apply] using same ((outer (bound t)).mono left) m
  have part {F} M (m : T.LiesOn (|R - W| ⊓ F) M) := small M (m.mono fun _ _ => min_le_left ..)
  have on {F} (m : T.LiesOn (|R - W| ⊓ F) N) : T.LiesOn F N := m.mono fun _ _ => min_le_right ..
  rw [move _ (part N m)]
  fin_cases i
  · rw [res_op ez]; exact first ((outer (bound t)).mono part) m
  · rw [res_op ez]; exact second ((outer (bound t)).mono part) m
  · have k := meet N (part N m) (Objects.LiesOn.of_smul (c := c) (on m))
    rw [(thick_liesOn _).res_eq_op ez (inner _).1 k, third (inner _) k]
  · exact away (inner _).1 (on m)

end FormsAsCovers.Summit.Near
