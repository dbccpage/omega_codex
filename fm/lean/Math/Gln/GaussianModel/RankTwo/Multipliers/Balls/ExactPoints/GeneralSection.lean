import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.SubsheafClassRules
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.GeneralSections
import Gln.GaussianModel.MaassForms.Variety.Limit.VolumeSemicontinuity

namespace RankTwoForms.Exact
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {R : Set Site} {ξ : S.SystemClass₂} {C N A B : (Fun k).Sub Unit} {ε : ℝ}

theorem vol_eq (X) : S.V.family.vol (S.V.family.cls fun _ => X) = dot (S.cls X) (S.cls X) / 2 := by simp [Varieties.vol, dot_cls, sq]

theorem vol_le {X : ℕ → Sys (Fun k)} (x : ∀ᶠ j in hyperfilter ℕ, S.Fixed (X j) ∧ S.cls (X j) ≼ ξ) : S.V.family.Rational X ∧
    ∀ v, (∀ᶠ j in hyperfilter ℕ, dot (S.cls (X j)) (S.cls (X j)) / 2 ≤ v) → S.V.family.vol (S.V.family.cls X) ≤ v := by
  have o : S.V.family.Over X := x.mono fun _ x => x.1.isOver
  have d {X} (x : S.Fixed X ∧ S.cls X ≼ ξ) (i) := (x.1.cls_fst i).ge.trans (x.2.fst i)
  have r := (o.rational (a := ξ.1) fun i Λ => le_of_tendsto (o.tendsto_tilt i Λ.cast_nonneg) (x.mono fun _ x =>
    (S.V.family.lim_const _).ge.trans ((Varieties.Rational.tilt_le x.1 i Λ).trans (d x i)))).1
  refine ⟨r, fun v l => Varieties.vol_le_of_terms (C := ‖ξ.1‖) r ((x.and l).mono fun j ⟨x, l⟩ => ?_)⟩
  simp only [Variety.family_term, Variety.family_unit, one_pow, mul_one]
  exact ⟨x.1, fun i => (d x i).trans ((le_abs_self _).trans (norm_le_pi_norm ξ.1 i)), (vol_eq (X j)).trans_le l⟩

theorem eventually_dot_le {X : ℕ → Sys (Fun k)} {W} (w : S.Fixed W) (x : ∀ᶠ j in hyperfilter ℕ, S.Fixed (X j) ∧ S.cls (X j) ≼ S.cls W)
    (h : S.V.family.cls X = S.V.family.cls fun _ => W) (n : Nef ξ) (e : 0 < ε) : ∀ᶠ j in hyperfilter ℕ, dot ξ (S.cls W - S.cls (X j)) ≤ ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (4 * (‖S.cls W‖ + ((S.cls W).1 0 + (S.cls W).1 1)))
  obtain ⟨P, p, near⟩ := n.exists_near d
  have r := vol_le (X := (fun _ => P) * X) (ξ := S.cls P + S.cls W) (x.mono fun _ x => ⟨p.mul x.1, by grw [Pi.mul_apply, cls_mul p x.1, x.2]⟩)
  by_contra c
  have l := r.2 (dot (S.cls (P * W)) (S.cls (P * W)) / 2 - ε / 2) (by
    filter_upwards [x, Ultrafilter.eventually_not.2 c] with j ⟨x, l⟩ c
    have b := (neg_le_abs _).trans (abs_dot_le (S.cls P - ξ) (S.cls W - S.cls (X j)))
    grw [near.le, norm_sub_le, (nef_cls (X j)).norm_le, l.fst, l.fst] at b
    have a := l.dot ((nef_cls W).add (nef_cls (X j)))
    simp only [Pi.mul_apply, cls_mul p x, cls_mul p w, dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, dot_comm _ (S.cls P),
      dot_comm (S.cls (X j)) (S.cls W)] at a b c ⊢
    linarith)
  rw [Varieties.cls_mul p (vol_le x).1, h, ← Varieties.cls_mul p w] at l
  linarith [(vol_eq (S := S) (P * W)).ge.trans l]

theorem exists_section (kc : S.V.const C) (kn : S.V.const N) (sa : S.V.Subsheaf A) (sb : S.V.Subsheaf B) (r : R.Countable) (c : On R C) (n : On R N) (a : On R A)
    (b : On Rᶜ B) (l : C ≤ N) (gen : exc C A = exc N A) (p : 0 < exc N A) (q : 0 < exc ⊤ B) (nef : Nef ξ) (e : 0 < ε) :
    ∃ G, S.V.const G ∧ On Rᶜ G ∧ rk G = exc ⊤ B ∧ dot ξ (S.poles (N ⊓ (A ⊔ B))) - dot ξ (S.poles ((C ⊔ N ⊓ G) ⊓ (A ⊔ B))) ≤ ε := by
  have v : S.Fixed (sys N A) := fixed_sys.2 ⟨kn, sa.1, p, Class.inf _ (subsheaf_const kn) sa⟩
  have x : S.Fixed (sys ⊤ B) := fixed_sys.2 ⟨Class.top _, sb.1, q, by simpa⟩
  have m {N} (_ : On R N) : sys ⊤ B * sys N A = sys N (A ⊔ B) := by rw [mul_comm, sys_mul (S := R) ‹_› a (by sites) b, inf_top_eq]
  have rank {N} (o : On R N) : exc N (A ⊔ B) = exc ⊤ B * exc N A := by simpa only [Sys.rank_mul, Sys.rank_sys] using congr($(m o).rank).symm
  have w := m n ▸ x.mul v
  obtain ⟨G, g, h⟩ := Varieties.Rational.exists_section x (fun _ => r) (.of_forall fun _ => ⟨by sites, b⟩)
  have z := g.cls_eq x v (K := fun _ => C) ⟨.of_forall fun _ => kc, .of_forall fun _ => l, by simp [gen, p.ne']⟩
    (h.mono fun _ h => ⟨Rᶜ, ⟨by sites, b, h.1⟩, by simp [n, a, c]⟩)
  rw [← Varieties.cls_mul x v] at z
  simp only [Pi.mul_def, m n, top_inf_eq, sup_comm B, inf_comm _ N] at z
  have i : ∀ᶠ j in hyperfilter ℕ, (sys (C ⊔ N ⊓ G j) (A ⊔ B)).IsSub S.V.const (sys N (A ⊔ B)) ∧ exc (C ⊔ N ⊓ G j) (A ⊔ B) = exc N (A ⊔ B) :=
    g.const.mono fun j g => ⟨Sys.isSub_sys (Class.sup _ kc (Class.inf _ kn g)) (by order) _,
      (excess_mono₃ (by order) le_rfl).antisymm (by rw [rank n, ← gen, ← rank c]; exact excess_mono₃ le_sup_left le_rfl)⟩
  obtain ⟨j, d, i, g, o, s, -⟩ := ((eventually_dot_le w (i.mono fun j i => ⟨w.sub i.1 (by simpa [i.2] using w.isOver.pos), cls_ideal w i.1 (by simp [i.2])⟩)
    z nef e).and (i.and (g.const.and h))).exists
  refine ⟨G j, g, o, s, ?_⟩
  rw [poles_kernel kn (Class.sup _ sa.1 sb.1), poles_kernel (Class.sup _ kc (Class.inf _ kn g)) (Class.sup _ sa.1 sb.1), i.2, ← dot_sub_right, ← smul_sub, dot_smul_right]
  exact (mul_le_mul_of_nonneg_left d (exc_nonneg ..)).trans (mul_le_of_le_one_left e.le ((excess_le_rk₂ ..).trans (rk_le_one _)))

end RankTwoForms.Exact
