import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.FixingAllFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.UnitsVanish
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Densities.ScaleBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory Powers Powers.Bands FormsAsCovers.Near
open Grand (Arith thetaCode HasField Fld)
open Grand.Volume (Exact graph_ofMap)
open FormsAsCovers.Bound.Base (Has value has_value)
open OpHom (ofFEmb)
open scoped Grand.Volume

theorem excess_range_le_excess_range_mul {Ω : Lin} [Tensor Ω] {φ : Spec Ω Ω} {e x e' x' : Op Ω} {V : Ω.Sub Unit} (idem : e * e = e) (a : Has φ e e') (b : Has φ x x') (he : e.range ≤ V)
    (hx : x.range ≤ V) (I) : exc x'.range (φ (e.ker ⊓ V) ⊔ I) ≤ exc (e' * x').range I := by
  have low : (x - e * x).range ≤ e.ker ⊓ V := fun v m => by
    obtain ⟨w, k⟩ := Op.mem_range.1 m
    obtain rfl : v = (fun _ => x w) - fun _ => e (x w) := funext fun _ => by simpa using k.symm
    exact ⟨by simp [show e (e (x w)) = _ from congr($idem (x w))], show _ - _ ∈ V from sub_mem (hx (Op.mem_range.2 ⟨w, rfl⟩)) (he (Op.mem_range.2 ⟨x w, rfl⟩))⟩
  have more := φ.map_le (x - e * x).graph .snd
  rw [show φ _ = _ from b.sub (a.mul b)] at more
  have le : x'.range ≤ (e' * x').range ⊔ (φ (e.ker ⊓ V) ⊔ I) := (add_sub_cancel (e' * x') x' ▸ Op.range_add_le :).trans (sup_le_sup_left (le_sup_of_le_left (more.trans (φ.mono low))) _)
  exact (excess_mono₃ le le_rfl).trans (le_trans (by simp [exc]) (excess_mono₃ (le_refl (e' * x').range) (le_sup_right (a := φ (e.ker ⊓ V)))))

variable {L L₁ : Lin} [World L] [Arith L] [World L₁] [Sheaves L₁] [Places L₁] {Y : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y} {S : Realisation M L₁}

local notation "𝔽" => CoverField.of M

theorem FactorDiagonalFamily.eventually_balanced (kit : FactorDiagonalFamily S.curve) (𝓣 : (𝔽).Two) : ∀ᶠ p in S.ext.copies, ∃ (T : _) (B : Diagonal.Base 𝓣 T), (∀ x, Yoneda.Fixes B x) ∧
    ∀ v ∈ Set.Ioo (0 : ℝ) 1, ∀ η > 0, ∃ w ≥ v, ∀ᶠ i in atTop, ∀ (N : ℚ) (s : Sight kit p) ⦃φ X⦄, Nice φ → 0 < mass φ → s.g.scale • φ ∘ s.g.q ≤ s.b.ψ → s.D.plane.B X →
      letI K := s.emb ((𝔽).leg₁ ((𝔽).flow (Real.log (N / Diagonal.scale L)) (B.P₂.J.K i 0 ⊓ B.P₂.J.V w)))
      s.g.scale * (mass φ * exc X K - (Real.log (N / Diagonal.scale L)).exp * B.P₂.J.μ i * (v + η - rk (X ⊓ K))) ≤ s.b.k * exc (s.φ X) (s.φ K ⊔ s.ideal (s.g.scale • φ ∘ s.g.q)) := by
  obtain ⟨⟨I, J, level, mem, most⟩, z, pos, -, act⟩ := And.intro (Yoneda.eventually_base 𝓣 S (Yoneda.eventually_fixes_all 𝓣)) (Closed.exists_flow M)
  have alg (i v) : S.curve.Alg (J.K i 0 ⊓ J.V v) := Class.inf _ (mem.K i 0) (S.curve.alg_of_const (mem.V v))
  filter_upwards [most, eventually_countable_forall.2 fun x : ℚ × ℕ × ℚ => (eventually_imp_distrib_left.2 (kit.balanced (S.curve.alg_tr (z (Real.log (x.1 / Diagonal.scale L))) (alg x.2.1 x.2.2)))).and
    ((incl_back S (S.curve.alg_tr (z (Real.log (x.1 / Diagonal.scale L))) (alg x.2.1 x.2.2))).and ((S.eventually_tr (alg x.2.1 x.2.2) (z (Real.log (x.1 / Diagonal.scale L)))).and
      ((S.ext.eventually_dom (J.K x.2.1 0)).and (S.ext.eventually_dom (J.V x.2.2)))))] with p ⟨B, fixes, eV, eK⟩ all
  refine ⟨_, B.2, fixes, fun v m η e => ?_⟩
  obtain ⟨w, lo, hi⟩ := exists_rat_btwn (lt_min m.2 (lt_add_of_pos_right v (half_pos e)))
  rw [lt_min_iff] at hi
  refine ⟨w, lo.le, (level w (m.1.trans lo) hi.1.le _ (half_pos e)).mono fun i ⟨⟨bdl, low⟩, zero⟩ N s φ X nice heavy top x => ?_⟩
  obtain ⟨bal, ⟨-, eq⟩, tr, a, b⟩ := all (N, i, w)
  dsimp only at bal eq tr a b
  generalize Real.log (N / Diagonal.scale L) = t at *
  have μ : B.2.P₂.J.μ i = J.μ i := congrArg (1 - ·) (((𝔽).incl.rk_eq _).symm.trans ((congrArg rk (eK i)).trans (p.emb.rk_eq a)))
  have μ0 : 0 ≤ J.μ i := sub_nonneg.2 (rk_le_one _)
  have exp : Y.exp (z t) = t.exp := congrArg Real.exp (pos t)
  have flow := S.curve.square.ht_tr (alg i w) bdl (z t); have few := S.curve.square.h0_tr (alg i w) (z t) (J.μ i)
  have same : back M p (S.curve.tr (z t) (J.K i 0 ⊓ J.V w)) = (𝔽).flow t (B.2.P₂.J.K i 0 ⊓ B.2.P₂.J.V w) := (𝔽).incl.isometry.injective <| by
    refine eq.trans (tr.trans (.trans (congrArg (M.act _ ·) ((p.emb.map_inf a b).trans ?_)) (act t _)))
    rw [Hom.map_inf, eK, eV]
  refine le_trans ?_ (same ▸ bal flow.1 s (ρ := t.exp * J.μ i) nice heavy top (by positivity) x)
  rw [exp] at flow few
  rw [show ht (S.curve.tr _ _) = _ from flow.2, show h0 ⊥ (S.curve.tr _ _) _ = _ from few, zero, μ]
  refine mul_le_mul_of_nonneg_left ?_ (s.g.scale_mem (s.g.bddAbove s.D)).1.le
  linear_combination t.exp * low + t.exp * J.μ i * hi.2.le

variable {n : ℕ} [HasField n]

set_option maxHeartbeats 800000 in
theorem isUsual_isTied [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] : (IsTied L n).IsUsual := by
  intro Y M Γ L₁ _ _ _ S D u 𝓣 rich eqs
  obtain ⟨kit⟩ : Nonempty (FactorDiagonalFamily S.curve) := inferInstance
  filter_upwards [kit.eventually_balanced 𝓣, kit.all_vanish rich eqs, eventually_grafts S (N := absolute L) kit (restriction M) (CoverField.of M).le_closure fun u _ => act_restriction u]
    with p ⟨T, B, fixes, bal⟩ van graft
  refine ⟨𝓣, T, B, fixes, fun L₂ _ _ _ R => ?_⟩
  obtain ⟨g, eq, copies⟩ := graft R
  refine ⟨g.scale, fun Ω _ _ _ k _ σ H => ?_⟩
  have scale := (g.scale_mem (g.bddAbove H.doubled)).1
  refine ⟨scale, fun G _ _ _ z => ?_⟩
  let s (m) : Sight kit p := { H, z, m, b := Classical.ofNonempty, g, copies }
  have nice {ψ} (h : FormsAsCovers.Period.Profile ψ) : Nice (FormsAsCovers.Period.Fast.extendedProfile Γ ψ) := have w := FormsAsCovers.Period.Fast.within_band_of_profile h
    ⟨⟨fun y => mul_nonneg (Nat.cast_nonneg _) (Function.extend_nonneg (f := FormsAsCovers.Period.Fast.incl Γ) (g := ψ) (e := 0) h.1 le_rfl y⁻¹), w.1.integrable_of_hasCompactSupport w.2, w.2⟩, w.1⟩
  have total (ψ) : mass (FormsAsCovers.Period.Fast.extendedProfile Γ ψ) = ∫ y, ψ y := FormsAsCovers.Period.Fast.integral_band_eq ψ
  have kills {ψ x χ} (m) (h : FormsAsCovers.Period.Profile ψ) (pos : 0 < ∫ y, ψ y) (mem : x ∈ Prod.map id (u p) '' Summit.Cover.larger S Γ D) (under : ψ ≤ x.1) (y : Nice χ) (top : χ ≤ (s m).b.ψ)
      (low : χ ≤ g.scale • lifted Γ ψ) {ρ : (H.banded z).ring →+* Op Ω} (r : ℝ) (le : ∀ a, ‖ρ a‖ = r * exc (value (s m).φ a.1).range ((s m).ideal χ)) (r0 : 0 < r) : H.Kills ρ x.2 := by
    obtain ⟨⟨_, v⟩, ⟨t, l⟩, rfl⟩ := mem
    replace l := (FormsAsCovers.Cover.GraphMeasures.profileDivisor_mono under).trans l
    replace l := (adj_mono l).trans (c := Y.adj (D v).1 ⊔ 0) fun y => by
      obtain k | k := le_total ((D v).1 y⁻¹) 0 <;> simp [Flow.adj, k]
    refine fun γ e => (van (s m) t (nice h) (total _ ▸ pos) (Rules.adj_adj.ge.trans l) y top (by rwa [show (s m).g.q = _ from eq]) _ (div_pos e r0)).mono
      fun _ => .imp fun a => .imp_right fun small => ?_
    obtain ⟨q, g, h, e, one, sub⟩ := H.doubled.exists_terms z (ofFEmb (turned _ σ) (Grand.Volume.ofMap a.1))
    refine ⟨q, g, h, e, one, (le h).trans_le ((le_div_iff₀' r0).1 (le_trans (excess_mono₃ ((sub (s m).b).trans_eq ?_) le_rfl) small))⟩
    rw [graph_ofFEmb, graph_ofMap]; rfl
  refine ⟨fun ψ m φ h pos le same => ?_, fun ψ x m h pos le mem under => kills m h pos mem under ⟨(s m).b.profile, (s m).b.continuous⟩ le_rfl ((s m).b.eq.trans_le le) 1
    (fun a => (rank_smul ..).trans (by simp [Sight.ideal]; rfl)) one_pos, g.scale_le H.doubled⟩
  have up : Nice (g.scale • lifted Γ ψ) := ((nice h).lift _).smul scale.le
  have size : mass (g.scale • lifted Γ ψ) = g.scale * ∫ y, ψ y := (mass_smul ..).trans (congrArg _ ((integral_lift _ (nice h).2).trans (total ψ)))
  obtain ⟨N, box, rank⟩ := H.exists_isBox z m φ up.1 (by rw [size]; positivity) le same
  have width := (s m).b.pos
  replace rank (a) : (s m).b.k * exc (value (s m).φ a.1).range ((s m).ideal (g.scale • lifted Γ ψ)) = (g.scale * ∫ y, ψ y) * ‖N.ρ a‖ := size ▸ rank a
  have norm (a) : ‖N.ρ a‖ = (s m).b.k / (g.scale * ∫ y, ψ y) * exc (value (s m).φ a.1).range ((s m).ideal (g.scale • lifted Γ ψ)) := by
    rw [div_mul_eq_mul_div, rank, mul_div_cancel_left₀ _ (by positivity)]
  replace le := le.trans (s m).b.eq.ge
  refine ⟨N, box, fun T T0 v mem η e => ?_, fun x mem under => kills m h pos mem under up le le_rfl _ norm (by positivity)⟩
  obtain ⟨w, more, bal⟩ := bal v mem _ (half_pos e)
  filter_upwards [bal, B.P₂.valid.thin.eventually_le_const (half_pos e), B.P₂.valid.thin.eventually_le_const mem.1] with i bal thin narrow E x defn fast fix
  specialize bal T (s m) (X := x.1.range) (nice h) (total _ ▸ pos) (by rwa [show (s m).g.q = _ from eq]) (Class.map _ fast)
  have time := Real.exp_log (div_pos ((Rat.cast_pos (K := ℝ)).2 T0) (Diagonal.scale_pos (L := L)))
  generalize Real.log (T / Diagonal.scale L) = t at *
  obtain ⟨τ, eτ⟩ : ∃ τ, (turned (.of M) σ).comp ((CoverField.of M).flows 0 t) = τ := ⟨_, rfl⟩
  rw [eτ] at defn fix
  have range (y) : (ofFEmb τ y).range = τ y.range := by change Lin.Sub.map _ (Op.graph _) = τ (Lin.Sub.map _ _); rw [graph_ofFEmb, Hom.map_map]
  have ker : (s m).emb ((CoverField.of M).leg₁ ((CoverField.of M).flow t (B.P₂.J.K i 0 ⊓ B.P₂.J.V w))) = E.1.ker ⊓ τ ((CoverField.of M).leg₂ (B.P₂.J.V w)) := by
    rw [defn, show (ofFEmb τ (B.O₂.e i)).ker = τ (B.O₂.e i).ker from (by
      change Lin.Sub.comap _ (Op.graph _) = τ (Lin.Sub.comap _ _); rw [graph_ofFEmb, Hom.map_comap]), B.O₂.ker_e, ← eτ]
    simp [Sight.emb, s]
  have hx : x.1.range ≤ τ ((CoverField.of M).leg₂ (B.P₂.J.V w)) := by
    rw [← fix]; refine Op.range_mul_le.trans ?_; rw [range, B.O₂.range_V]; exact τ.mono ((CoverField.of M).leg₂.mono (B.P₂.valid.mono more))
  have he : E.1.range = τ ((CoverField.of M).leg₂ (B.P₂.J.V (B.P₂.J.μ i))) := by rw [defn, range, B.O₂.range_e]; simp [Diagonal.Jets.μ]
  have small : ‖E.1 * x.1‖ ≤ η / 2 := (rank_mul_le_left ..).trans ((congrArg rk he).trans_le (by rwa [Emb.rk_eq, Emb.rk_eq, B.P₂.valid.rk_μ]))
  have int (a : (H.banded z).ring) := has_value ((s m).b.integral H.doubled (H.doubled.integral le_rfl (s m).b a))
  have val : (s m).φ x.1.range = (value (s m).φ x.1).range := (((s m).b.extends_val _).fast (Class.map _ fast)).trans
    ((Hom.map_map ..).trans (congrArg (Lin.Sub.map .snd) ((((s m).b.extends_val _).fast fast).symm.trans (int x))))
  have key := excess_range_le_excess_range_mul (by rw [defn, ← _root_.map_mul, B.O₂.idem_e]) (int E) (int x) (he.trans_le (τ.mono ((CoverField.of M).leg₂.mono (B.P₂.valid.mono (narrow.trans more))))) hx
    ((s m).ideal (g.scale • lifted Γ ψ))
  have meet : rk (x.1.range ⊓ (E.1.ker ⊓ τ ((CoverField.of M).leg₂ (B.P₂.J.V w)))) = ‖x.1‖ - ‖E.1 * x.1‖ := by
    rw [← inf_assoc, inf_right_comm, inf_eq_left.2 hx, ← Grand.Volume.exc_range_ker_eq_norm_mul, excess_eq_rank_sub_rank_inf₂]; exact (sub_sub_cancel ..).symm
  rw [← ((int E).mul (int x)).value_eq] at key
  rw [ker, val, excess_eq_rank_sub_rank_inf₂ x.1.range, meet, total, show (s m).g.q = _ from eq] at bal
  replace bal := bal.trans ((mul_le_mul_of_nonneg_left key width.le).trans_eq ((rank (E * x)).trans (mul_assoc ..)))
  replace bal := le_of_mul_le_mul_left bal scale
  have := Diagonal.scale_pos (L := L); have μ0 := B.P₂.valid.pos i
  rw [show ‖B.O₂.cells.p i‖ = B.P₂.J.μ i from (B.O₂.rank_p B.P₂.valid_on i).trans (by simp [Diagonal.Jets.μ]), (div_eq_iff this.ne').1 time.symm]
  refine le_of_mul_le_mul_left (le_trans ?_ bal) pos
  change _ ≤ _ * (‖x.1‖ - _) - _
  field_simp; nlinarith [mul_le_mul_of_nonneg_left small (mul_pos t.exp_pos μ0).le]

end FormsAsCovers.Summit.Prime
