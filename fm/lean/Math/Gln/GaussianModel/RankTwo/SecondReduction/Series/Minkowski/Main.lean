import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.Staircase
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.SemistableClassification
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.Hall
import Gln.GaussianModel.RankTwo.Planes.Matrices.AbsoluteValues
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.UniformiserPowers
import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.LargeExtensions.TiltedSlopes

noncomputable section
namespace RankTwoForms.Integers.Minkowski
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Limit Maass Lin.Sub Filter Topology

variable {L : Lin} [World L] {ι : Type} [Finite ι] {V : L.Div} {U : L.Sub ι} {P : L.Sub (ι ⊕ ι)}

theorem isMor_iff {D E} : IsMor D E P ↔ Bdl P ∧ rk P = rk (P.map .fst) ∧ deg D (P.map .fst) ≤ deg (Sum.elim D E) P :=
  ⟨fun m => ⟨m.1, rk_mor m, m.3⟩, fun ⟨b, r, d⟩ => ⟨b, fun _ k => mem_bot.1 ((show P.comap .inr = ⊥ from rk_eq_zero.1 (by linarith [rk_map_fst_add P])).le (mem_comap_inr.2 k)), d⟩⟩

theorem isMor_ext {K : Lin} [World K] (φ : Ext L K) : IsMor 0 (fun _ => φ.div V) (φ P) ↔ IsMor 0 (fun _ => V) P := by
  rw [isMor_iff, isMor_iff, φ.bdl_iff, ← Hom.map_map, φ.rk_eq, φ.rk_eq]
  refine and_congr_right fun b => ?_
  rw [← φ.deg_eq _ b, ← φ.deg_eq _ (Bdl.map b)]; congr! 3; exacts [by ext1; simp, by ext1 (_ | _) <;> simp]

theorem between_graph {B : L.Div} (m : IsMor 0 (fun _ => V) P) (p : 0 ≤ V) (z : 0 ≤ vol (Sum.elim (fun _ => B) fun _ => 0) P) (n : B ≤ 0) :
    Between V B (P.map (.pair (.fst : Mat (ι ⊕ ι) ι) (1 : Mat (ι ⊕ ι) (ι ⊕ ι)))) (P.map .fst) P := by
  have i : ∀ x ∈ P, (Mat.pair (.fst : Mat (ι ⊕ ι) ι) (1 : Mat (ι ⊕ ι) (ι ⊕ ι))).app x = 0 → x = 0 := by simp +contextual [funext_iff]
  refine .of_deg ?_ (Bdl.map m.bdl) (le_trans (by simpa using m.degree) (deg_le_map (D := Sum.elim 0 fun _ => V) (.pair .fst (.one (by simp [p]))) m.bdl i))
    (le_trans (by simpa [deg]) (deg_le_map (D := Sum.elim (fun _ => B) fun _ => 0) (.pair .fst (.one (by simp [n]))) m.bdl i))
  have e x y : (P.map (.pair (.fst : Mat (ι ⊕ ι) ι) (1 : Mat (ι ⊕ ι) (ι ⊕ ι)))).Rel x y ↔ y ∈ P ∧ Mat.fst.app y = x := by
    simp [Lin.Sub.Rel, Sum.elim_eq_iff, ← and_assoc]
  simp only [graphIso_iff, e]
  refine ⟨by simp, by simp [eq_comm, Pi.zero_def], by simp, fun y => ⟨fun ⟨a, b⟩ => ?_, by simp +contextual [Pi.zero_def]⟩⟩
  rw [Mat.pull_app] at b
  have c := m.functional (fun k => y (.inr k)) (by rw [← b]; exact mem_iff_rel.1 a)
  ext (i | i); exacts [congrFun b i, congrFun c i]

variable [GaussianFoundations.Integers.Large L]

theorem exists_semistable [HasPoles V] (b : Bdl U) (lo : SlopesGe 0 ⊥ U (-ddeg V)) :
    ∃ P : L.Sub (ι ⊕ ι), IsMor 0 (fun _ => V) P ∧ P.map .fst = U ∧ Semistable (ddeg V) P := by
  choose Γ m src t s using exists_nearly_semistable b lo
  obtain ⟨K, _, ⟨Λ, -⟩⟩ := exists_power L
  obtain ⟨φ, keeps, term, old⟩ := Λ.exists_ext
  have small : Tendsto (fun n : ℕ => ddeg V / (n + 1)) (hyperfilter ℕ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ddeg V)).mono_left Nat.hyperfilter_le_atTop
  have lim := (small.const_add (ddeg V)).mul_const (rk U)
  obtain ⟨S, c, o⟩ := exists_on U
  obtain ⟨g, P, fix, h⟩ := Λ.exists_lim_perm (X := Γ)
    (.of_ht_le ((lim.eventually_le_const (lt_add_one _)).mono fun n l => ⟨(m n).bdl, (div_one _).trans_le ((t n).trans l)⟩)) c
  have bdl n := (subbundle_perm_iff (g n)).2 (m n).bdl
  have source : P.map .fst = φ U := (h.map _).unique (by simpa only [← Hom.map_map, src, On.fixed o (fix _)] using old U)
  have r : rk P = rk U := tendsto_nhds_unique h.tendsto_rk (by simp [rk_mor (m _), src])
  have best : Tendsto (fun n => ht (perm (g n) (Γ n)) / 1) (hyperfilter ℕ) (𝓝 (vol (Sum.elim 0 fun _ => φ.div V) P + ht U)) :=
    ((h.tendsto_vol _).add_const _).congr fun n => by
      have := (m n).deg_eq; rw [src, deg_zero, deg] at this
      rw [show (fun i => Λ.term n (Sum.elim (0 : ι → K.Div) (fun _ : ι => φ.div V) i)) = Sum.elim (0 : ι → L.Div) fun _ => V by ext1 (_ | _) <;> simp [term],
        vol_perm, ht_perm _ (m n).bdl]; linarith
  obtain ⟨bP, tP⟩ := h.ht_le_of_tendsto (.of_forall fun n => ⟨bdl n, le_rfl⟩) best
  have mor : IsMor 0 (fun _ => φ.div V) P := isMor_iff.2 ⟨bP, by simpa [source], by rw [source, deg_zero, φ.ht_eq b, deg]; linarith⟩
  have e := mor.deg_eq; rw [source, deg_zero, φ.ht_eq b, deg] at e
  have near := Limit.Best.slopesNear (D := 0) (a := -ddeg V) ⟨Λ.to_bot, fun _ => Bdl.bot, by simp⟩ ⟨h, bdl, by convert best; linarith⟩ (fun _ => bot_le) small
    (.of_forall fun n X x _ l => by
      simpa [ht_perm _ x] using s n (perm (g n)⁻¹ X) (by simpa) bot_le (by simpa using (perm (g n)⁻¹).mono l))
  replace tP := (h.ht_le_of_tendsto (.of_forall fun n => ⟨bdl n, by simpa [ht_perm _ (m n).bdl] using t n⟩) lim).2
  obtain ⟨Q, _, i, j, -, -, k, all⟩ := GaussianFoundations.Integers.Large.copy φ keeps.slopes (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
    (fun _ => U.prod U) (fun _ => V) fun _ => P
  obtain ⟨⟨P, rfl⟩, ⟨Z, z, z'⟩, D, d, rfl⟩ := all 0
  rw [i.bdl_iff] at bP; rw [i.rk_eq] at r
  refine ⟨j P, by rwa [isMor_ext, ← isMor_ext i, d], ?_, j.bdl_iff.2 bP, by simpa [i.ht_eq bP, j.ht_eq bP, r] using tP, fun X x _ l => ?_⟩
  · rw [← Hom.map_map, show P.map .fst = Z.map .fst from i.eq_iff.1 (by simpa [z])]; simp [z']
  have := k (D := 0) (w := ddeg (j.div D)) (m := 0) Bdl.bot bP bot_le (fun X x _ l => ?_) X x (by simp) l
  · simp [rk_bot] at this ⊢; linarith
  have := near (i X) (i.bdl_iff.2 x) bot_le (i.mono l); simp [i.ht_eq x, rk_bot] at this ⊢; linarith

theorem of_poles [HasPoles V] (c4 : Splitting.C4 L) : Minkowski V := by
  refine ⟨fun {ι κ _ _ U C x} b p s n r => ?_⟩
  simp only [envelope_iff]
  obtain rfl | p := p.eq_or_lt
  · simpa only [zero_smul, Iso] using (semistable_neutral n).iso c4 (semistable_neutral (neutral_iff_le.2 ⟨b, by simpa using s ⊥ Bdl.bot le_rfl bot_le⟩)) r
  have := HasPoles.smul (V := V) p; have v := this.pos.1
  obtain ⟨P, m, rfl, t⟩ := exists_semistable (V := x • V) b (by simpa using s)
  obtain ⟨Γ, k, rfl, -, z⟩ := exists_pole V p n
  have u : Semistable (ddeg (x • V)) Γ := ⟨k.bdl, by simpa only [n.2, zero_add, ← rk_mor k] using ht_mor k v, fun Y y _ l => by
    have := layer (x := ddeg (x • V)) v ⟨Bdl.bot, Bdl.top, bot_le⟩ (by simpa using slopesLe_bot _) y le_top
    rw [show Y ⊓ ker .fst = ⊥ by simpa [rk_mor (k.restrict y l)] using rk_exact .fst Y, 
      bot_unique ((Lin.Sub.map_mono _ ((red _).mono l)).trans z.le)] at this
    simpa [rk_bot] using this⟩
  obtain ⟨R, h⟩ := u.iso c4 t (by rwa [rk_mor k, rk_mor m])
  have e := mul_rk_map_red v .fst Γ; rw [z, rk_bot, Reduction.lenAt_fst v] at e
  exact ⟨_, by simpa only [zero_add, add_zero, neg_add_cancel] using
    ((between_graph (B := -(x • V)) k v (by linarith) (by simpa using v)).trans h).trans (between_graph m v (by simp) le_rfl).symm⟩

variable {τ : Scale} (W : AllFields τ L)

omit [GaussianFoundations.Integers.Large L] in
open Maass.Reduction.ValuationRanks.Valuations in
theorem hasPoles_infty : HasPoles W.infty := by
  have v : PosDiv W.infty := ⟨W.infty_nonneg, by simp⟩
  refine ⟨v, fun {s} pos => ?_⟩
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h := exponent_floor (τ := τ) p s
  have m {k s} (h : Exponent p τ k s) : (Adic.Scalars.val (h.act W.rat)).Mor 0 fun _ => s • W.infty - s • W.rat.div (spot p) :=
    Lin.Map.mor_iff.2 ⟨W.rat.bdl_graph _ h.admissible, by
      rw [deg_zero, ht_top, neg_zero]; refine (W.rat.deg_graph (.unit τ) h.admissible h.sizeLe).ge.trans_eq ?_
      congr; simp [sizes, smul_sub, AllFields.infty]⟩
  have q := Places.smul_div_nonneg pos.le (W.rat.div_nonneg (spot p))
  refine ⟨_, (m h).mono (fun _ => le_rfl) fun _ => sub_le_self _ q, Reduction.graph_map_fst fun _ _ => Lin.Map.rel_graph .., by simp, bot_unique fun x k => ?_⟩
  have z := reduces_zero_of_deg (U := s • W.rat.div (spot p)) (fun _ _ => Lin.Map.rel_graph ..) (m h.neg).bundle_graph₃ (m h.neg).deg_eq (Subtype.ext <| funext fun z => by
    simpa [mul_min_of_nonneg _ _ pos.le, AllFields.infty] using congrArg (s * ·.1 z) (W.rat.div_inf (v := spot p) (w := none) (by simp [spot])))
    (by simpa using q) (fun _ => le_of_eq (by module)) (v.smul pos)
  obtain ⟨y, k⟩ := mem_map_fst.1 k
  refine mem_bot.2 ((z.rel_iff (fun _ _ => Lin.Map.rel_graph ..) y x).1 ?_).symm
  rwa [show (Adic.Scalars.val (h.neg.act W.rat)).graph = (Adic.Scalars.val (h.act W.rat)).graph.relSymm from
    graph_inv (Units.map Adic.Scalars.val.toMonoidHom (.mkOfMulEqOne _ _ (h.act_mul_neg W.rat))), Spec.map_relSymm, rel_relSymm]

instance : Minkowski W.infty :=
  have := hasPoles_infty W; of_poles (Splitting.c4_of_primes W.splitting.sequence)

end RankTwoForms.Integers.Minkowski
